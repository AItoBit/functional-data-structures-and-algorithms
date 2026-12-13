import Prob.Online
import Mathlib.Algebra.BigOperators.Field

/-! # Exact success probability for on-line hiring

Swapping positions inside the first i interviews does not affect whether
the next interview is the overall winner. Weighted exchangeability below
derives the independence used in the analysis from a uniform permutation.
-/

open Finset Equiv
namespace CLRS.Prob.Online
noncomputable section

variable {n k i : ℕ}

def mean (f : Order n → ℝ) : ℝ := (∑ p, f p) / (n.factorial:ℝ)

theorem mean_one (n : ℕ) : mean (n:=n) (fun _ => 1) = 1 := by
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  simp [mean,Order,Fintype.card_perm,hn]

theorem mean_sum {ι : Type} (s : Finset ι) (f : ι → Order n → ℝ) :
    mean (fun p => ∑ j ∈ s, f j p) = ∑ j ∈ s, mean (f j) := by
  simp only [mean]
  rw [sum_comm, sum_div]

variable [NeZero n]

/-- Every position carries the same mass for any weight invariant under
transpositions in the observed block. -/
theorem point_equal (hi : 0 < i) (g : Order n → ℝ)
    (inv : ∀ a ∈ front n i, ∀ b ∈ front n i, ∀ p : Order n, g (p * swap a b) = g p)
    {a b : Fin n} (ha : a ∈ front n i) (hb : b ∈ front n i) :
    mean (fun p => if best p i = a then g p else 0) =
      mean (fun p => if best p i = b then g p else 0) := by
  unfold mean
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight (swap a b)) (fun p : Order n =>
    if best p i = a then g p else 0)]
  refine sum_congr rfl fun p _ => ?_
  change (if best (p * swap a b) i = a then g (p * swap a b) else 0) = _
  rw [swap_best p hi ha hb, inv a ha b hb p]
  have e : swap a b (best p i) = a ↔ best p i = b := by
    have h : swap a b (best p i) = swap a b b ↔ best p i = b := (swap a b).injective.eq_iff
    rwa [swap_apply_right] at h
  simp only [e]

private theorem weighted_sum (s : Finset (Fin n)) (i : ℕ) (g : Order n → ℝ) :
    (∑ j ∈ s, mean (fun p => if best p i = j then g p else 0)) =
      mean (fun p => if best p i ∈ s then g p else 0) := by
  rw [← mean_sum s (fun j p => if best p i = j then g p else 0)]
  simp

theorem point_mass (hi : 0 < i) (hin : i ≤ n) (g : Order n → ℝ)
    (inv : ∀ a ∈ front n i, ∀ b ∈ front n i, ∀ p : Order n, g (p * swap a b) = g p)
    {a : Fin n} (ha : a ∈ front n i) :
    mean (fun p => if best p i = a then g p else 0) = mean g / i := by
  have hip : (i:ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hip).mpr

  have e := weighted_sum (front n i) i g
  have h : ∀ p : Order n, best p i ∈ front n i := fun p => (best_spec p hi).1
  simp only [h, if_true] at e
  rw [← e]
  have hc := sum_congr (s₁:=front n i) (s₂:=front n i) rfl
    (fun j hj => point_equal hi g inv hj ha)
  rw [hc, sum_const, nsmul_eq_mul,card_front hin,mul_comm]

theorem block_mass (hi : 0 < i) (hin : i ≤ n) (hki : k ≤ i) (g : Order n → ℝ)
    (inv : ∀ a ∈ front n i, ∀ b ∈ front n i, ∀ p : Order n, g (p * swap a b) = g p) :
    mean (fun p => if best p i ∈ front n k then g p else 0) = k * (mean g / i) := by
  rw [← weighted_sum]
  have hc := sum_congr (s₁:=front n k) (s₂:=front n k) rfl
    (fun j hj => point_mass hi hin g inv (front_mono hki hj))
  rw [hc,sum_const,nsmul_eq_mul,card_front (hki.trans hin)]

def winnerAt (j : Fin n) (p : Order n) : ℝ := if best p n = j then 1 else 0

theorem winner_mass (j : Fin n) : mean (winnerAt j) = 1 / n := by
  have ha : j ∈ front n n := mem_front.mpr j.isLt
  simpa only [winnerAt, mean_one] using
    (point_mass (NeZero.pos n) le_rfl (fun _ => 1) (by intros; rfl) ha)

theorem winner_invariant (j : Fin n) (a : Fin n) (ha : a ∈ front n j.val)
    (b : Fin n) (hb : b ∈ front n j.val) (p : Order n) :
    winnerAt j (p * swap a b) = winnerAt j p := by
  have e : swap a b j = j := by
    refine swap_apply_of_ne_of_ne ?_ ?_
    · exact (ne_of_gt (show a < j from mem_front.mp ha))
    · exact (ne_of_gt (show b < j from mem_front.mp hb))
  have ee : swap a b (best p n) = j ↔ best p n = j := by
    have h : swap a b (best p n) = swap a b j ↔ best p n = j := (swap a b).injective.eq_iff
    rwa [e] at h
  unfold winnerAt
  rw [swap_best p (NeZero.pos n) (mem_front.mpr a.isLt) (mem_front.mpr b.isLt)]
  simp only [ee]

/-- Joint probability factors as Pr(Bᵢ) Pr(Oᵢ), with j = i−1. -/
theorem joint (j : Fin n) (hk : 0 < k) (hj : k ≤ j.val) :
    mean (fun p => if best p j.val ∈ front n k then winnerAt j p else 0) =
      mean (winnerAt j) * mean (fun p : Order n => if best p j.val ∈ front n k then 1 else 0) ∧
    mean (fun p : Order n => if best p j.val ∈ front n k then 1 else 0) = k / (j.val:ℝ) := by
  rw [block_mass (hk.trans_le hj) j.isLt.le hj _ (winner_invariant j),
    block_mass (hk.trans_le hj) j.isLt.le hj (fun _ => 1) (by intros; rfl), mean_one]
  constructor <;> ring

def probability (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  mean (fun p : Order n => if hire p k = best p n then 1 else 0)

def formula (n k : ℕ) : ℝ := (k:ℝ) / n * ∑ i ∈ Ico k n, 1 / (i:ℝ)

theorem success_at (j : Fin n) (hk : 0 < k) (hkn : k < n) :
    mean (fun p => if best p n = j then (if hire p k = j then 1 else 0) else 0) =
      if k ≤ j.val then (k:ℝ)/n * (1 / (j.val:ℝ)) else 0 := by
  by_cases h : k ≤ j.val
  · rw [if_pos h]
    have e : ∀ p : Order n,
        (if best p n = j then (if hire p k = j then (1:ℝ) else 0) else 0) =
        if best p j.val ∈ front n k then winnerAt j p else 0 := by
      intro p
      by_cases hj : best p n = j
      · simp only [hj,if_true,winnerAt,success_iff p hk hkn j hj,h,true_and]
      · simp [hj,winnerAt]
    simp only [e]
    rw [(joint j hk h).1,(joint j hk h).2,winner_mass]
    ring
  · rw [if_neg h]
    have e (p : Order n) : hire p k ≠ j := fun hj => h (hj ▸ after_cutoff p hkn)
    simp [e,mean]

theorem probability_eq (hk : 0 < k) (hkn : k < n) : probability n k = formula n k := by
  let f (j : Fin n) (p : Order n) : ℝ :=
    if best p n = j then (if hire p k = j then 1 else 0) else 0
  have e (p : Order n) : ∑ j, f j p = if hire p k = best p n then 1 else 0 := by
    simp [f]
  have h : (range n).filter (fun j => k ≤ j) = Ico k n := by
    ext x; simp [and_comm]
  unfold probability formula
  simp_rw [← e]
  rw [mean_sum univ f]
  simp only [f,success_at _ hk hkn]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if k ≤ j then (k:ℝ)/n * (1 / (j:ℝ)) else 0), ← sum_filter,h,mul_sum]

end
end CLRS.Prob.Online
