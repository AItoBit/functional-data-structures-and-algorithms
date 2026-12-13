import Quick.CoreSort
import Mathlib.Data.Fin.Tuple.Basic

namespace CLRS.Quick.Core
variable {α : Type*} [LinearOrder α]

/-- Every processed key qualifies. Each exchange is with itself. -/
theorem scan_all_le {A : Arr α} {x : α} {j f : ℕ} (r : ℕ)
    (h : ∀ i, j ≤ i → i < j+f → A i ≤ x) :
    scan r x f j j A = (j+f,A) := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    rw [scan,if_pos (h j le_rfl (by omega))]
    have e : swap A j j = A := by funext i; simp [swap]
    rw [e,ih (j:=j+1) (by intro i hi hu; exact h i (by omega) (by omega))]
    congr 1
    omega

theorem partition_max_last (p r : ℕ) (A : Arr α) (h : p ≤ r)
    (le : ∀ i, p ≤ i → i ≤ r → A i ≤ A r) :
    partition p r A = (r,A) := by
  unfold partition
  rw [scan_all_le r (by intro i hi hu; exact le i hi (by omega))]
  simp [show p+(r-p)=r by omega]
  funext k
  simp [swap]

theorem partition_equal (p r : ℕ) (A : Arr α) (h : p ≤ r)
    (eq : ∀ i, p ≤ i → i ≤ r → A i = A r) :
    partition p r A = (r,A) :=
  partition_max_last p r A h (by intro i hi hu; rw [eq i hi hu])

/-- An equal block can use its middle position as the pivot. Scan the
active prefix to detect equality before falling back to ordinary Lomuto. -/
def equalCheck (p : ℕ) (x : α) (A : Arr α) : ℕ → Bool
  | 0 => true
  | k+1 => equalCheck p x A k && decide (A (p+k) = x)

theorem equalCheck_iff (A : Arr α) (p f : ℕ) (x : α) :
    equalCheck p x A f = true ↔ ∀ i, p ≤ i → i < p+f → A i = x := by
  induction f with
  | zero => simp [equalCheck]; exact fun i a b => False.elim (by omega)
  | succ f ih =>
    simp only [equalCheck,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · intro ⟨hl,hr⟩ i a b
      by_cases e : i = p+f
      · simpa [e] using hr
      · exact hl i a (by omega)
    · intro h
      exact ⟨fun i a b => h i a (by omega),h _ (by omega) (by omega)⟩

def middlePartition (p r : ℕ) (A : Arr α) : ℕ × Arr α :=
  if equalCheck p (A r) A (r-p) then ((p+r)/2,A) else partition p r A

theorem middle_equal (p r : ℕ) (A : Arr α) (h : p ≤ r)
    (eq : ∀ i, p ≤ i → i ≤ r → A i = A r) :
    middlePartition p r A = ((p+r)/2,A) := by
  unfold middlePartition
  rw [if_pos ((equalCheck_iff A p _ _).mpr (by
    intro i hi hu
    exact eq i hi (by omega)))]

theorem middle_spec (p r : ℕ) (A : Arr α) (h : p ≤ r) :
    let q := (middlePartition p r A).1
    let B := (middlePartition p r A).2
    p ≤ q ∧ q ≤ r ∧ Permutes p r A B ∧
      (∀ i, p ≤ i → i < q → B i ≤ B q) ∧ (∀ i, q < i → i ≤ r → B q ≤ B i) := by
  unfold middlePartition
  by_cases e : equalCheck p (A r) A (r-p) = true
  · simp only [if_pos e]
    have H (i : ℕ) (a : p ≤ i) (b : i ≤ r) : A i = A r := by
      by_cases hr : i = r
      · rw [hr]
      · exact (equalCheck_iff A p _ _).mp e i a (by omega)
    refine ⟨by omega,by omega,Permutes.refl _ _ _,?_ ,?_⟩
    · intro i a b
      rw [H i a (by omega), H ((p+r)/2) (by omega) (by omega)]
    · intro i a b
      rw [H i (by omega) b, H ((p+r)/2) (by omega) (by omega)]
  · simp only [if_neg e]
    obtain ⟨⟨a,b,c,d⟩,_,e⟩ := partition_spec p r A h
    exact ⟨a,b,e,c,fun _ x y => (d _ x y).le⟩

/-- Partition makes one comparison per loop iteration and one final exchange. -/
def partitionComparisons (p r : ℕ) := r-p
def partitionVisits (p r : ℕ) := r-p+1
theorem partitionVisits_eq {p r : ℕ} (h : p ≤ r) : partitionVisits p r = r+1-p := by
  unfold partitionVisits
  omega

theorem quick_descending (choose : Strategy (α:=OrderDual α)) (p r : ℕ)
    (A : Arr α) (h : 0 < p) :
    let B : Arr α := (@quick (OrderDual α) (OrderDual.instLinearOrder α) choose p r A).1
    Permutes p r A B ∧ ∀ i j, p ≤ i → i ≤ j → j ≤ r → B j ≤ B i :=
  by
    obtain ⟨P,S⟩ := @quick_correct (OrderDual α) (OrderDual.instLinearOrder α) choose p r A h
    exact ⟨P,fun i j a b c => S i j a b c⟩

/-- Exact execution of the example in Figure 7.1 and Exercise 7.1-1. -/
def array (l : List ℕ) : Arr ℕ := fun i => l[i-1]?.getD 0

def entries (A : Arr ℕ) (n : ℕ) := (List.range n).map (fun i => A (i+1))

theorem figure_partition :
    let z := partition 1 8 (array [2,8,7,1,3,5,6,4])
    let q := z.1; let B := z.2
    q = 4 ∧ entries B 8 = [2,1,3,4,7,5,6,8] := by decide +kernel

theorem exercise_partition :
    let z := partition 1 12 (array [13,19,9,5,12,8,7,4,21,2,6,11])
    let q := z.1; let B := z.2
    q = 8 ∧ entries B 12 = [9,5,8,7,4,2,6,11,21,13,19,12] := by decide +kernel

end CLRS.Quick.Core
