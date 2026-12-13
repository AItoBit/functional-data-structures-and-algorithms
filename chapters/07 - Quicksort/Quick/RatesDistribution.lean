import Quick.RatesPivot
import Quick.CoreMean

/-! # Balance probabilities for the concrete partition -/
namespace CLRS.Quick.Rates
open Finset Core
noncomputable section

/-- A fixed position in a uniformly permuted input has each rank with
the same probability. -/
theorem coordinate_uniform {n : ℕ} (position k : Fin n) :
    Expect.mean (fun p : Expect.Order n => if p position = k then 1 else 0) = 1/(n:ℝ) := by
  let F (i : Fin n) (p : Expect.Order n) : ℝ := if p position = i then 1 else 0
  have same (i : Fin n) : Expect.mean (F i) = Expect.mean (F k) := by
    unfold Expect.mean
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i k))
    intro p
    have e : Equiv.swap i k (p position) = k ↔ p position = i := by
      rw [Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right]
    change (if p position = i then (1:ℝ) else 0) =
      if Equiv.swap i k (p position) = k then 1 else 0
    simp only [e]
  have total : (∑ i, Expect.mean (F i)) = 1 := by
    rw [← Expect.mean_sum]
    simp_rw [F,Finset.sum_ite_eq,mem_univ,if_true,Expect.mean_const]
  simp_rw [same] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  apply (eq_div_iff (show (n:ℝ) ≠ 0 by exact_mod_cast n.ne_of_gt k.pos)).mpr
  linarith

theorem finite_good_mean (n : ℕ) (α : ℝ) :
    (∑ q : Fin n, if q.val ∈ goodRanks n α then (1:ℝ) else 0)/(n:ℝ) =
      goodProbability n α := by
  unfold goodProbability
  rw [Fin.sum_univ_eq_sum_range (fun q => if q ∈ goodRanks n α then (1:ℝ) else 0),Finset.sum_boole]
  congr 3
  ext q
  simp only [mem_filter,goodRanks] at *
  tauto

/-- The good-rank count also applies when the pivot is chosen uniformly
from a fixed distinct-key input by the swap-before-partition procedure. -/
theorem actual_balance {β : Type*} [LinearOrder β] {A : Arr β} {p r : ℕ}
    (h : p ≤ r) (d : DistinctOn p r A) (α : ℝ) :
    (∑ i : Fin (r+1-p),
      if (randomPartition p r A i).1-p ∈ goodRanks (r+1-p) α then (1:ℝ) else 0) /
      ((r+1-p:ℕ):ℝ) = goodProbability (r+1-p) α := by
  rw [← finite_good_mean]
  congr 1
  apply Fintype.sum_equiv (rankEquiv h d)
  intro i
  rfl

theorem random_order_balance {n : ℕ} (position : Fin n) (α : ℝ) :
    Expect.mean (fun p : Expect.Order n => if (p position).val ∈ goodRanks n α then 1 else 0) =
      goodProbability n α := by
  have e (p : Expect.Order n) :
      (if (p position).val ∈ goodRanks n α then (1:ℝ) else 0) =
       ∑ q : Fin n, if p position = q then
         (if q.val ∈ goodRanks n α then 1 else 0) else 0 := by
    rw [Finset.sum_ite_eq,if_pos (mem_univ _)]
  simp_rw [e,Expect.mean_sum]
  have m (q : Fin n) :
      Expect.mean (fun p : Expect.Order n => if p position = q then
           (if q.val ∈ goodRanks n α then (1:ℝ) else 0) else 0) =
        (if q.val ∈ goodRanks n α then (1:ℝ) else 0)/(n:ℝ) := by
    by_cases h : q.val ∈ goodRanks n α
    · simpa only [if_pos h] using coordinate_uniform position q
    · simp [if_neg h,Expect.mean_const]
  rw [sum_congr rfl (fun q _ => m q),← sum_div,finite_good_mean]

/-- The uniform-input array holds the ranks 0 through n−1 in its active
one-based prefix. -/
def permutationInput {n : ℕ} (p : Expect.Order n) (i : ℕ) : ℕ :=
  if h : i-1 < n then (p ⟨i-1,h⟩).val else 0

theorem permutationInput_distinct {n : ℕ} (p : Expect.Order n) :
    DistinctOn 1 n (permutationInput p) := by
  intro i hi j hj e
  have a : i-1<n := by obtain ⟨_,_⟩ := hi; omega
  have b : j-1<n := by obtain ⟨_,_⟩ := hj; omega
  simp only [permutationInput,dif_pos a,dif_pos b] at e
  have h := Fin.val_eq_of_eq (p.injective (Fin.ext e))
  change i-1 = j-1 at h
  obtain ⟨_,_⟩ := hi
  obtain ⟨_,_⟩ := hj
  omega

theorem permutation_rank {n : ℕ} (p : Expect.Order n) (x : Fin n) :
    smaller 1 n (permutationInput p) x.val = x.val := by
  conv => rhs; rw [← card_range x.val]
  unfold smaller
  apply card_bij (fun i hi => (p ⟨i-1,by
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hi).1
    omega⟩).val)
  · intro i hi
    obtain ⟨hi,hlt⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    simpa only [mem_range,permutationInput,dif_pos (show i-1 < n by omega)] using hlt
  · intro i hi j hj h
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hi).1
    obtain ⟨c,d⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have e := Fin.val_eq_of_eq (p.injective (Fin.ext h))
    change i-1 = j-1 at e
    omega
  · intro j hj
    have h := mem_range.mp hj
    let i := p.symm ⟨j,h.trans x.isLt⟩
    have hi := i.isLt
    have pe : (p i).val = j := by simp [i]
    have nlt : i.val+1-1 < n := by omega
    have e : (⟨i.val+1-1,nlt⟩ : Fin n) = i := Fin.ext (by change i.val+1-1 = i.val; omega)
    have hval : permutationInput p (i.val+1) = j := by
      unfold permutationInput
      rw [dif_pos nlt,e,pe]
    refine ⟨i.val+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rw [hval]; exact h⟩,?_⟩
    rw [e,pe]

theorem last_partition_rank {n : ℕ} (hn : 0 < n) (p : Expect.Order n) :
    (partition 1 n (permutationInput p)).1-1 = (p ⟨n-1,by omega⟩).val := by
  let A := permutationInput p
  let z := partition 1 n A
  obtain ⟨h,e,P⟩ := partition_spec 1 n A hn
  change Parted 1 z.1 n z.2 at h
  change z.2 z.1 = A n at e
  change Permutes 1 n A z.2 at P
  change z.1-1 = _
  rw [← rank_of_partition h (P.distinct (permutationInput_distinct p)),e,smaller_perm P]
  unfold A
  rw [show permutationInput p n = (p ⟨n-1,by omega⟩).val by
    unfold permutationInput
    rw [dif_pos (by omega)]]
  exact permutation_rank p _

/-- Exercise 7.2-6 on the actual last-pivot array partition for uniformly
random distinct input orders. -/
theorem deterministic_balance {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1/2) :
    |Expect.mean (fun p : Expect.Order n => if
        (partition 1 n (permutationInput p)).1-1 ∈ goodRanks n α then 1 else 0)
      - (1-2*α)| ≤ 2/(n:ℝ) := by
  simp_rw [last_partition_rank (by omega : 0 < n)]
  rw [random_order_balance]
  exact good_probability_error hn ha ha'

end
end CLRS.Quick.Rates
