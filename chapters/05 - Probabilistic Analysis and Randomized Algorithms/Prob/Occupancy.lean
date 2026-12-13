import Prob.Indicators

/-! # Occupancy, collision pairs and the priority range

The sample space consists of all maps from labelled positions into labelled
bins, with equal mass on each map. This realizes independent uniform choices.
-/

open Finset
noncomputable section
namespace CLRS.Prob.Occupancy
open Indicators

variable {n b : ℕ}

/-- Conditioning on all coordinates except i leaves one possible value
for a match with coordinate j. This proves equation (5.6). -/
theorem match_pair (hb : 0 < b) (i j : Fin n) (h : i ≠ j) :
    prob (fun w : Fin n → Fin b => w i = w j) = 1 / b := by
  letI : NeZero b := ⟨hb.ne'⟩
  let δ := {l : Fin n // l ≠ i}
  let k : δ := ⟨j,h.symm⟩
  let e := Equiv.piSplitAt i (fun _ => Fin b)
  unfold prob
  rw [reindex e (fun w : Fin n → Fin b => bit (w i = w j))
    (fun p => bit (p.1 = p.2 k)) (fun _ => rfl)]
  have hp : (Fintype.card (δ → Fin b):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Fintype.sum_prod_type, sum_comm]
  simp only [bit_ite, Fintype.sum_ite_eq', Fintype.card_prod, Nat.cast_mul,
    Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp; ring

def collisions (w : Fin n → Fin b) : ℝ :=
  ∑ i, ∑ j, if i < j then bit (w i = w j) else 0

theorem mean_pairs (n : ℕ) (hb : 0 < b) :
    avg (fun w : Fin n → Fin b => collisions w) = n * ((n:ℝ)-1) / (2*b) := by
  unfold collisions
  rw [pair_mean n (fun w : Fin n → Fin b => fun i j => bit (w i = w j))
    (1/b) (fun i j h => match_pair hb i j h.ne)]
  ring

theorem collision_lower (w : Fin n → Fin b) :
    1 ≤ bit (Function.Injective w) + collisions w := by
  have pos (i j : Fin n) : 0 ≤ if i < j then bit (w i = w j) else 0 := by
    split <;> simp [bit_nonneg]
  have row (i : Fin n) : 0 ≤ ∑ j, if i < j then bit (w i = w j) else 0 :=
    sum_nonneg fun j _ => pos i j
  by_cases hw : Function.Injective w
  · rw [bit_yes hw]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => row i)
  rw [bit_no hw, zero_add]
  have witness : ∃ i j, i < j ∧ w i = w j := by
    unfold Function.Injective at hw
    push_neg at hw
    obtain ⟨i,j,e,h⟩ := hw
    rcases lt_or_gt_of_ne h with a|a
    · exact ⟨i,j,a,e⟩
    · exact ⟨j,i,a,e.symm⟩
  obtain ⟨i,j,h,e⟩ := witness
  exact le_trans (by rw [if_pos h,bit_yes e])
    ((single_le_sum (f:=fun t => if i < t then bit (w i = w t) else 0)
      (fun t _ => pos i t) (mem_univ j)).trans
      (single_le_sum (fun t _ => row t) (mem_univ i)))

theorem no_collision (n : ℕ) (hb : 0 < b) :
    1 - n * ((n:ℝ)-1) / (2*b) ≤ prob (fun w : Fin n → Fin b => Function.Injective w) := by
  letI : NeZero b := ⟨hb.ne'⟩
  have h := avg_mono (fun w : Fin n → Fin b => collision_lower w)
  rw [avg_const,avg_add,mean_pairs n hb] at h
  exact sub_le_iff_le_add.mpr h

/-- Exercise 5.3-5. A cubic range even gives failure at most (n-1)/(2n²). -/
theorem priorities (hn : 0 < n) :
    1 - 1 / (n:ℝ) ≤ prob (fun w : Fin n → Fin (n^3) => Function.Injective w) := by
  refine le_trans ?_ (no_collision n (pow_pos hn 3))
  push_cast
  apply sub_le_sub_left
  have h : (0:ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) h).mpr
  nlinarith [pow_pos h 3, sq_nonneg (n:ℝ)]

/-- Number of hits on a fixed bin. -/
def hits (j : Fin b) (w : Fin n → Fin b) : ℕ :=
  ∑ i, if w i = j then 1 else 0

theorem hits_cons (j x : Fin b) (w : Fin n → Fin b) :
    hits j (Fin.cons x w : Fin (n+1) → Fin b) =
      (if x = j then 1 else 0) + hits j w := by
  unfold hits
  rw [Fin.sum_univ_succ]
  simp

def mass (j : Fin b) (n k : ℕ) :=
  ∑ w : Fin n → Fin b, bit (hits j w = k)

/-- Split off one ball. A miss can go to b−1 bins and a hit to one. -/
theorem mass_step (j : Fin b) (n k : ℕ) :
    mass j (n+1) k = ((b:ℝ)-1) * mass j n k +
      (if k = 0 then 0 else mass j n (k-1)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin b)
  unfold mass
  rw [← e.sum_comp (fun w => bit (hits j w = k)), Fintype.sum_prod_type, sum_comm]
  have aux (w : Fin n → Fin b) :
      (∑ x : Fin b, bit (hits j (e (x,w)) = k)) =
        ((b:ℝ)-1) * bit (hits j w = k) + bit (1 + hits j w = k) := by
    have piece (x : Fin b) : bit (hits j (e (x,w)) = k) =
        bit (hits j w = k) + (if x = j then bit (1 + hits j w = k) - bit (hits j w = k) else 0) := by
      change bit (hits j (Fin.cons x w : Fin (n+1) → Fin b) = k) = _
      rw [hits_cons]
      by_cases h : x = j <;> simp [h]
    simp_rw [piece]
    simp [sum_add_distrib]
    ring
  simp_rw [aux]
  rw [sum_add_distrib, ← mul_sum]
  congr 1
  cases k with
  | zero => simp [bit_ite]
  | succ k =>
    simp [add_comm 1]

/-- Count the full binomial law before normalization. -/
theorem binomial_count (j : Fin b) (n k : ℕ) :
    mass j n k = (n.choose k : ℝ) * ((b:ℝ)-1)^(n-k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [mass, hits, bit_ite]
  | succ n ih =>
    rw [mass_step,ih,ih]
    cases k with
    | zero => simp [pow_succ', mul_comm]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero, Nat.choose_succ_succ, Nat.cast_add]
      by_cases h : k < n
      · rw [show n-k = n-(k+1)+1 by omega, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
        simp

theorem binomial_law (j : Fin b) (n k : ℕ) :
    prob (fun w : Fin n → Fin b => hits j w = k) =
      (n.choose k : ℝ) * ((b:ℝ)-1)^(n-k) / (b:ℝ)^n := by
  rw [← binomial_count j]
  simp [prob,avg,mass,Fintype.card_fun]

theorem expected_hits (j : Fin b) (n : ℕ) :
    avg (fun w : Fin n → Fin b => (hits j w : ℝ)) = n / b := by
  letI : NeZero b := ⟨(Fin.pos j).ne'⟩
  simp only [hits, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, avg_sum]
  simp_rw [coordinate (f := fun x : Fin b => if x = j then (1:ℝ) else 0)]
  simp [avg, div_eq_mul_inv]

def countBins (k : ℕ) (w : Fin n → Fin b) : ℝ := ∑ j, bit (hits j w = k)

theorem occupancy (n k : ℕ) (_hb : 0 < b) :
    avg (fun w : Fin n → Fin b => countBins k w) =
      b * ((n.choose k : ℝ) * ((b:ℝ)-1)^(n-k) / (b:ℝ)^n) := by
  unfold countBins
  rw [avg_sum]
  change ∑ j : Fin b, prob (fun w : Fin n → Fin b => hits j w = k) = _
  simp [binomial_law]

/-- Exercise 5.4-6. Includes the 1-by-1 experiment. -/
theorem empty_and_singleton (hn : 0 < n) :
    avg (fun w : Fin n → Fin n => countBins 0 w) = n * (1-1/(n:ℝ))^n ∧
    avg (fun w : Fin n → Fin n => countBins 1 w) = n * (1-1/(n:ℝ))^(n-1) := by
  rw [occupancy n 0 hn, occupancy n 1 hn, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.sub_zero, Nat.cast_one, one_mul, show 1 - 1 / (n:ℝ) = (n-1)/(n:ℝ) by field_simp]
  simp only [div_pow]
  constructor
  · trivial
  · have h : (n:ℝ)^n = (n:ℝ)^(n-1) * n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [h]; field_simp; ring

end CLRS.Prob.Occupancy
