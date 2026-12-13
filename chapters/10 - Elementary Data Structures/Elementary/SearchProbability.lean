import Elementary.Search
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact counting on independent uniform random draws for Problem 10-3. -/
namespace CLRS.Elementary.CompactSearch

open Finset
open scoped BigOperators

/-- Sum over every length-`t` tape on the `n` compact indices, with
multiplicity one for each tape. -/
def mass (n : ℕ) : ℕ → (List ℕ → ℕ) → ℕ
  | 0, f => f []
  | t + 1, f => ∑ j ∈ range n, mass n t (fun js => f (j :: js))

theorem mass_mono (n t : ℕ) {f g : List ℕ → ℕ}
    (h : ∀ js, js.length = t → f js ≤ g js) : mass n t f ≤ mass n t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    simp only [mass]
    exact sum_le_sum fun j _ => ih fun js hjs => h (j :: js) (by simp [hjs])

theorem mass_congr (n t : ℕ) {f g : List ℕ → ℕ}
    (h : ∀ js, js.length = t → f js = g js) : mass n t f = mass n t g :=
  le_antisymm (mass_mono _ _ fun js hjs => (h js hjs).le)
    (mass_mono _ _ fun js hjs => (h js hjs).ge)

theorem mass_const (n t c : ℕ) : mass n t (fun _ => c) = c * n ^ t := by
  induction t with
  | zero => simp [mass]
  | succ t ih => simp [mass, ih, pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem mass_add (n t : ℕ) (f g : List ℕ → ℕ) :
    mass n t (fun js => f js + g js) = mass n t f + mass n t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp [mass, ih, sum_add_distrib]

theorem mass_sum {ι : Type*} (n t : ℕ) (s : Finset ι) (f : ι → List ℕ → ℕ) :
    mass n t (fun js => ∑ i ∈ s, f i js) = ∑ i ∈ s, mass n t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_const]
  | insert i s hi ih => simp [hi, mass_add, ih]

theorem mass_append (n t u : ℕ) (f : List ℕ → ℕ) :
    mass n (t + u) f =
      mass n t (fun pre => mass n u (fun post => f (pre ++ post))) := by
  induction t generalizing f with
  | zero => simp [mass]
  | succ t ih => simp [Nat.succ_add, mass, ih]

theorem mass_scale (n t c : ℕ) (f : List ℕ → ℕ) :
    mass n t (fun js => f js * c) = mass n t f * c := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => simp [mass, ih, sum_mul]

/-- A rank stays below a threshold exactly when the starting rank is
below it and the sampled rank avoids the eligible interval. -/
theorem jump_below {q i j s : ℕ} (his : i < s) :
    jump q i j < s ↔ ¬ (s ≤ j ∧ j ≤ q) := by
  unfold jump
  split_ifs <;> omega

/-- The probability numerator of finishing below rank `s`. For a target
at `q < n`, the interval from `s` through `q` contains `q+1-s` eligible
draws. This is the exact independent-draw count used by part (c). -/
theorem mass_below {n q s : ℕ} (hq : q < n) (t i : ℕ) :
    mass n t (fun js => if sampled q js i < s then 1 else 0) =
      if i < s then (n - (q + 1 - s)) ^ t else 0 := by
  induction t generalizing i with
  | zero => simp [mass, sampled]
  | succ t ih =>
    by_cases hi : i < s
    · simp only [mass, sampled, ih, hi, if_pos]
      let excluded := Ico s (q + 1)
      have hs : excluded ⊆ range n := by
        intro j hj
        have := mem_Ico.mp hj
        exact mem_range.mpr (by omega)
      have partition :
          (∑ j ∈ range n, if jump q i j < s then (n - (q + 1 - s)) ^ t else 0) =
            ∑ _j ∈ range n \ excluded, (n - (q + 1 - s)) ^ t := by
        rw [← sum_filter]
        congr 1
        ext j
        simp [excluded, jump_below hi, Nat.lt_succ_iff]
      rw [partition, sum_const, card_sdiff hs, card_range, Nat.card_Ico]
      rw [pow_succ']
      rfl
    · simp only [mass, sampled, ih, hi, if_false]
      apply sum_eq_zero
      intro j _
      have h := jump_ge q i j
      simp [show ¬ jump q i j < s by omega]

/-- Finite tail-sum identity for a bounded natural-valued random variable. -/
theorem indicator_sum {x n : ℕ} (h : x ≤ n) :
    ∑ r ∈ range n, (if r < x then 1 else 0 : ℕ) = x := by
  rw [← sum_filter]
  have hs : (range n).filter (· < x) = range x := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [hs]
  simp

/-- Part (c) in integer counts, before division by the number of tapes. -/
theorem distance_mass_bound {n q : ℕ} (hq : q < n) (t : ℕ) :
    mass n t (fun js => q - sampled q js 0) ≤ ∑ r ∈ range n, (n - (r + 1)) ^ t := by
  have rep :
      mass n t (fun js => q - sampled q js 0) =
        ∑ r ∈ range n, mass n t (fun js => if sampled q js 0 < q - r then 1 else 0) := by
    rw [← mass_sum]
    apply mass_congr
    intro js _
    rw [← indicator_sum (show q - sampled q js 0 ≤ n by omega)]
    apply sum_congr rfl
    intro r _
    have h : (r < q - sampled q js 0) ↔ sampled q js 0 < q - r := by omega
    simp only [h]
  rw [rep]
  apply sum_le_sum
  intro r hr
  rw [mass_below hq]
  by_cases h : 0 < q - r
  · rw [if_pos h, show q + 1 - (q - r) = r + 1 by omega]
  · simp [h]

theorem increment_power (r t : ℕ) : (t + 1)*r^t + r^(t+1) ≤ (r+1)^(t+1) := by
  induction t with
  | zero => simp [Nat.add_comm]
  | succ t ih =>
    rw [pow_succ (r+1) (t+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right (r+1) ih)
    rw [pow_succ r (t+1), pow_succ r t]
    nlinarith only [Nat.zero_le (r ^ t * (t + 1))]

/-- Part (d), obtained by summing the discrete power increments. -/
theorem power_sum (n t : ℕ) : (t+1) * (∑ r ∈ range n, r^t) ≤ n^(t+1) := by
  induction n with
  | zero => simp [Nat.add_comm]
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, add_comm]
    exact (Nat.add_le_add_left ih _).trans (increment_power n t)

theorem distance_power_sum (n t : ℕ) :
    (∑ r ∈ range n, (n - (r+1))^t) = ∑ r ∈ range n, r^t := by
  rw [← sum_range_reflect (fun r : ℕ => r^t) n]
  apply sum_congr rfl
  intro r _
  rw [show n - (r + 1) = n - 1 - r by omega]

/-- Part (e), with exact integer numerators. -/
theorem distance_times {n q : ℕ} (hq : q < n) (t : ℕ) :
    (t+1)*mass n t (fun js => q - sampled q js 0) ≤ n^(t+1) := by
  have h := distance_mass_bound hq t
  rw [distance_power_sum] at h
  exact (Nat.mul_le_mul_left (t+1) h).trans (power_sum n t)

/-- Expected iteration count is normalized by the number of equally
likely tapes. -/
def mean (n t : ℕ) (f : List ℕ → ℕ) : ℚ := mass n t f / (n:ℚ)^t

theorem mean_distance {n q : ℕ} (hq : q < n) (t : ℕ) :
    mean n t (fun js => q - sampled q js 0) ≤ (n:ℚ)/(t+1) := by
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : (0:ℚ) < (t:ℚ)+1 := by positivity
  have hd : (0:ℚ) < (n:ℚ)^t := pow_pos hn t
  rw [mean, div_le_div_iff₀ hd ht]
  have h := distance_times hq t
  push_cast at h ⊢
  rw [mul_comm _ ((t:ℚ)+1), ← pow_succ']
  exact_mod_cast h


theorem mean_mono (n t : ℕ) {f g : List ℕ → ℕ}
    (h : ∀ js, js.length = t → f js ≤ g js) : mean n t f ≤ mean n t g := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast mass_mono n t h
  · positivity

theorem mean_const {n : ℕ} (hn : 0 < n) (t c : ℕ) : mean n t (fun _ => c) = c := by
  unfold mean
  rw [mass_const]
  push_cast
  apply mul_div_cancel_right₀
  exact pow_ne_zero t (by exact_mod_cast hn.ne')

theorem mean_add (n t : ℕ) (f g : List ℕ → ℕ) :
    mean n t (fun js => f js + g js) = mean n t f + mean n t g := by
  simp [mean, mass_add, add_div]

/-- Part (c) as a probability bound. -/
theorem mean_tail_bound {n q : ℕ} (hq : q < n) (t : ℕ) :
    mean n t (fun js => q - sampled q js 0) ≤
      ∑ r ∈ range n, (1 - ((r:ℚ)+1)/n)^t := by
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ (↑(∑ r ∈ range n, (n - (r+1))^t) : ℚ) / (n:ℚ)^t := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast distance_mass_bound hq t) (by positivity)
    _ = _ := by
      rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro r hr
      have h := mem_range.mp hr
      rw [Nat.cast_pow, Nat.cast_sub (show r + 1 ≤ n by omega), Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv, ← div_pow]
      congr 1
      rw [sub_div, div_self hn.ne']

/-- Part (b) with the random loop and residual scan charged one unit each. -/
theorem mean_split_toll {n q : ℕ} (hq : q < n) (t : ℕ) :
    mean n t (fun js => (splitSearch q js 0).2) ≤
      (t:ℚ) + mean n t (fun js => q - sampled q js 0) := by
  have hn : 0 < n := by omega
  calc
    _ ≤ mean n t (fun js => t + (q - sampled q js 0)) := by
      apply mean_mono
      intro js hjs
      simpa [hjs] using (split_spec js (Nat.zero_le q)).2
    _ = _ := by rw [mean_add, mean_const hn]

/-- Part (f), with the sharper denominator `t+1`. -/
theorem mean_split_bound {n q : ℕ} (hq : q < n) (t : ℕ) :
    mean n t (fun js => (splitSearch q js 0).2) ≤ (t:ℚ) + (n:ℚ)/(t+1) :=
  (mean_split_toll hq t).trans (add_le_add_left (mean_distance hq t) _)

theorem mean_split_over_t {n q t : ℕ} (hq : q < n) (ht : 0 < t) :
    mean n t (fun js => (splitSearch q js 0).2) ≤ (t:ℚ) + (n:ℚ)/t := by
  refine (mean_split_bound hq t).trans (add_le_add_left ?_ _)
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast ht)
  linarith

theorem mean_append_bound {n t u : ℕ} (hn : 0 < n) (f g : List ℕ → ℕ)
    (h : ∀ pre post, f (pre ++ post) ≤ g pre) :
    mean n (t+u) f ≤ mean n t g := by
  have bound : mass n (t+u) f ≤ mass n t g * n ^ u := by
    rw [mass_append, ← mass_scale]
    apply mass_mono
    intro pre _
    rw [← mass_const]
    apply mass_mono
    intro post _
    exact h pre post
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  calc
    _ ≤ (↑(mass n t g * n^u):ℚ)/(n:ℚ)^(t+u) :=
      div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)
    _ = mean n t g := by
      rw [mean, pow_add, Nat.cast_mul, Nat.cast_pow, mul_div_mul_right _ _ (pow_ne_zero _ hnq.ne')]

/-- The expected costs are coupled using the same tape and a split at a
deterministic length. The remaining draws cannot slow down the interleaved
search beyond the sequential cost. -/
theorem mean_interleaved_bound {n q : ℕ} (hq : q < n) (t u : ℕ) :
    mean n (t+u) (fun js => (interleaved q js 0).2) ≤ (t:ℚ) + (n:ℚ)/(t+1) := by
  refine le_trans (mean_append_bound (show 0 < n by omega) _ _ ?_) (mean_split_bound hq t)
  intro pre post
  exact interleaved_le_split pre post le_rfl (Nat.zero_le q)

/-- Part (g). On a full length-`n` tape the original loop consumes at most
`n` draws, and its expected iteration count is at most `3⌊√n⌋`. -/
theorem mean_interleaved_sqrt {n q : ℕ} (hq : q < n) :
    mean n n (fun js => (interleaved q js 0).2) ≤ 3*(n.sqrt:ℚ) := by
  let t := n.sqrt
  let u := n - t
  have htu : t + u = n := Nat.add_sub_of_le (Nat.sqrt_le_self n)
  have he := mean_interleaved_bound hq t u
  rw [htu] at he
  have ht : (1:ℚ) ≤ t := by
    exact_mod_cast (Nat.sqrt_pos.mpr (show 0 < n by omega))
  have square : (n:ℚ) < ((t:ℚ)+1)*((t:ℚ)+1) := by
    exact_mod_cast Nat.lt_succ_sqrt n
  have hf : (n:ℚ)/((t:ℚ)+1) < (t:ℚ)+1 :=
    (div_lt_iff₀ (by positivity)).mpr square
  change _ ≤ 3*(t:ℚ)
  linarith

end CLRS.Elementary.CompactSearch
