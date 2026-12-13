import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Finset

namespace CLRS.HashTables.Chaining

/-- Finite expectations. Each outcome is equiprobable. -/
def mean [Fintype Ω] (f : Ω → ℚ) : ℚ := (∑ o, f o) / Fintype.card Ω

theorem mean_add [Fintype Ω] (f g : Ω → ℚ) :
    mean (fun o => f o + g o) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_sum [Fintype Ω] {τ : Type*} (S : Finset τ) (f : τ → Ω → ℚ) :
    mean (fun o => ∑ i ∈ S, f i o) = ∑ i ∈ S, mean (f i) := by
  simp only [mean]
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem mean_const [Fintype Ω] [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hn : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, hn]

section
variable [Fintype Ω] {m : ℕ}

/-- The collision indicator. -/
def collide (h : Ω → ℕ → Fin m) (i j : ℕ) (o : Ω) : ℚ :=
  if h o i = h o j then 1 else 0

/-- The diagonal law follows from the uniform two-coordinate law by summing
over all slots. This is the only randomness assumption used by the costs. -/
def UniformPairs (h : Ω → ℕ → Fin m) (n : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ n → ∀ a b : Fin m,
    mean (fun o => if h o i = a ∧ h o j = b then (1 : ℚ) else 0) = 1 / (m : ℚ)^2

theorem collision_probability {h : Ω → ℕ → Fin m} {n i j : ℕ} (hm : 0 < m)
    (hu : UniformPairs h n) (ij : i < j) (jn : j ≤ n) :
    mean (collide h i j) = 1 / (m : ℚ) := by
  have eq (o : Ω) : collide h i j o =
      ∑ a : Fin m, if h o i = a ∧ h o j = a then (1 : ℚ) else 0 := by
    unfold collide
    rw [Finset.sum_eq_single (h o i)]
    · simp [eq_comm]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  rw [show collide h i j = fun o => ∑ a : Fin m,
    if h o i = a ∧ h o j = a then (1 : ℚ) else 0 from funext eq, mean_sum]
  simp only [hu i j ij jn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm']
  ring

/-- Every unordered colliding pair contributes once at its later key. -/
def collisions (h : Ω → ℕ → Fin m) (n : ℕ) (o : Ω) : ℚ :=
  ∑ j ∈ range n, ∑ i ∈ range j, collide h i j o

theorem mean_collisions {h : Ω → ℕ → Fin m} {n : ℕ} (hm : 0 < m)
    (hu : UniformPairs h n) :
    mean (collisions h n) = (n : ℚ) * (n - 1 : ℕ) / (2 * m) := by
  unfold collisions
  rw [mean_sum]
  calc
    (∑ j ∈ range n, mean (fun o => ∑ i ∈ range j, collide h i j o))
      = ∑ j ∈ range n, (j : ℚ) / m := by
        apply sum_congr rfl
        intro j hj
        rw [mean_sum]
        rw [sum_congr rfl (fun i hi => collision_probability hm hu
          (mem_range.mp hi) (Nat.le_of_lt (mem_range.mp hj)))]
        simp [nsmul_eq_mul, div_eq_mul_inv]
    _ = _ := by
      simp only [div_eq_mul_inv, ← sum_mul]
      have hsum : (∑ j ∈ range n, (j : ℚ)) * 2 = (n : ℚ) * (n - 1 : ℕ) := by
        have H := congrArg (fun x : ℕ => (x : ℚ)) (sum_range_id_mul_two n)
        push_cast at H
        exact H
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [← hsum]
      field_simp [hm']
      ring

/-- Query index n is absent. Only the n earlier stored keys are examined. -/
def unsuccessful (h : Ω → ℕ → Fin m) (n : ℕ) (o : Ω) : ℚ :=
  ∑ i ∈ range n, collide h i n o

theorem mean_unsuccessful {h : Ω → ℕ → Fin m} {n : ℕ} (hm : 0 < m)
    (hu : UniformPairs h n) : mean (unsuccessful h n) = (n : ℚ) / m := by
  unfold unsuccessful
  rw [mean_sum, sum_congr rfl (fun i hi => collision_probability hm hu (mem_range.mp hi) le_rfl)]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Summing successful searches over insertion-order indices counts one key
per hit plus one encounter for each colliding pair. Dividing by n chooses
a stored query uniformly. -/
def successful (h : Ω → ℕ → Fin m) (n : ℕ) (o : Ω) : ℚ :=
  (n + collisions h n o) / n

theorem mean_successful [Nonempty Ω] {h : Ω → ℕ → Fin m} {n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hu : UniformPairs h n) : mean (successful h n) = 1 + (n - 1 : ℕ) / (2 * (m : ℚ)) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : successful h n = (fun o => (1 : ℚ) + collisions h n o / n) := by
    funext o
    rw [successful, add_div, div_self hn']
  rw [eq, mean_add, mean_const]
  congr 1
  unfold mean
  simp only [div_eq_mul_inv, ← sum_mul]
  have hmean := mean_collisions hm hu
  unfold mean at hmean
  rw [mul_right_comm _ (n : ℚ)⁻¹]
  rw [← div_eq_mul_inv (∑ o, collisions h n o) (Fintype.card Ω : ℚ), hmean]
  field_simp [hn']
  ring

/-- Total scan bound over all physical slots. For each stored record
potentially relocated, charge its entire source chain. This is the sum
of squared bucket lengths, or the number of ordered pair matches with
self-pairs included. A free slot incurs no relocation scan. -/
def relocationCharge (h : Ω → ℕ → Fin m) (n : ℕ) (o : Ω) : ℚ :=
  ∑ j ∈ range n, ∑ i ∈ range n, collide h i j o

omit [Fintype Ω] in
/-- The scan charge is also the sum of squared chain lengths, one full
chain-length charge for each possible occupied relocation target. -/
theorem relocation_slotwise (h : Ω → ℕ → Fin m) (n : ℕ) (o : Ω) :
    relocationCharge h n o =
      ∑ a : Fin m, (∑ i ∈ range n, if h o i = a then (1 : ℚ) else 0)^2 := by
  let I (a : Fin m) (i : ℕ) : ℚ := if h o i = a then 1 else 0
  have E (i j : ℕ) : collide h i j o = ∑ a : Fin m, I a j * I a i := by
    unfold collide
    rw [Finset.sum_eq_single (h o j)]
    · simp [I]
    · intro a _ ne
      simp [I, Ne.symm ne]
    · simp
  unfold relocationCharge
  simp_rw [E]
  change (∑ j ∈ range n, ∑ i ∈ range n, ∑ a : Fin m, I a j * I a i) =
    ∑ a : Fin m, (∑ i ∈ range n, I a i)^2
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ j ∈ range n, ∑ a : Fin m, ∑ i ∈ range n, I a j * I a i :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

omit [Fintype Ω] in
theorem relocation_pairs (h : Ω → ℕ → Fin m) (n : ℕ) (o : Ω) :
    relocationCharge h n o = n + 2 * collisions h n o := by
  induction n with
  | zero => simp [relocationCharge, collisions]
  | succ n ih =>
    unfold relocationCharge at *
    rw [sum_range_succ]
    have left :
        (∑ j ∈ range n, ∑ i ∈ range (n+1), collide h i j o) =
          (∑ j ∈ range n, ∑ i ∈ range n, collide h i j o) +
            (∑ j ∈ range n, collide h j n o) := by
      simp only [sum_range_succ (fun i => collide h i _ o)]
      rw [sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      simp [collide, eq_comm]
    rw [left, ih, sum_range_succ]
    unfold collisions
    rw [sum_range_succ]
    simp only [collide, if_pos rfl, if_pos trivial, Nat.cast_succ]
    ring

/-- Under fresh uniform hashing, the expected relocation scan per insertion
is at most two record visits when all records fit into the array. -/
theorem expected_relocation [Nonempty Ω] {h : Ω → ℕ → Fin m} {n : ℕ}
    (hm : 0 < m) (hn : n ≤ m) (hu : UniformPairs h n) :
    mean (relocationCharge h n) / m ≤ 2 := by
  have E : relocationCharge h n = (fun o => (n : ℚ) + 2 * collisions h n o) :=
    funext (relocation_pairs h n)
  have K : mean (fun o => 2 * collisions h n o) = 2 * mean (collisions h n) := by
    unfold mean
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [E, mean_add, mean_const, K, mean_collisions hm hu]
  have mm : (0 : ℚ) < m := by exact_mod_cast hm
  have nle : (n : ℚ) ≤ m := by exact_mod_cast hn
  have lle : ((n-1 : ℕ) : ℚ) ≤ m := by exact_mod_cast (Nat.sub_le n 1).trans hn
  have hnon : (0 : ℚ) ≤ n := by exact_mod_cast Nat.zero_le n
  have ae : ((n : ℚ) + 2 * (n * ((n-1 : ℕ) : ℚ) / (2 * m))) / m =
      (n : ℚ) / m + ((n : ℚ) / m) * (((n-1 : ℕ) : ℚ) / m) := by
    field_simp [mm.ne']
    ring
  rw [ae]
  have a : (n : ℚ) / m ≤ 1 := (div_le_iff₀ mm).mpr (by simpa using nle)
  have b : ((n-1 : ℕ) : ℚ) / m ≤ 1 := (div_le_iff₀ mm).mpr (by simpa using lle)
  have c := mul_le_mul_of_nonneg_left b (div_nonneg hnon mm.le)
  calc
    _ ≤ (n : ℚ) / m + ((n : ℚ) / m) * 1 := add_le_add_left c _
    _ ≤ (1 : ℚ) + 1 := by rw [mul_one]; exact add_le_add a a
    _ = _ := by ring

end

/-- A universe larger than n times its range contains n distinct colliders. -/
theorem large_fiber [Fintype α] [Fintype ι] (h : α → ι) (n : ℕ)
    (large : n * Fintype.card ι < Fintype.card α) :
    ∃ (j : ι) (s : Finset α), s.card = n ∧ ∀ x ∈ s, h x = j := by
  classical
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := h) (by simpa [Nat.mul_comm] using large)
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hj)
  exact ⟨j, s, hc, fun x hx => (Finset.mem_filter.mp (hs hx)).2⟩

end CLRS.HashTables.Chaining
