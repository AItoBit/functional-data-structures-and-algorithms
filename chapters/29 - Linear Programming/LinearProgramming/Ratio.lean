import LinearProgramming.Simplex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.LinearCombination

open Matrix
namespace CLRS.LinearProgramming

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

/-- At a feasible basis, a row minimizing the positive-coefficient ratios
preserves feasibility. Zero ratios are allowed. -/
theorem ratio_feasible (D : Dictionary ι K) {l e : ι}
    (hl : l ∈ D.basic) (he : e ∉ D.basic) (hp : 0 < D.A l e)
    (hb : ∀ i ∈ D.basic, 0 ≤ D.b i)
    (minRatio : ∀ i ∈ D.basic, 0 < D.A i e →
      D.b l / D.A l e ≤ D.b i / D.A i e) :
    ∀ i ∈ (D.pivot l e).basic, 0 ≤ (D.pivot l e).b i := by
  intro i hi
  have q : 0 ≤ D.b l / D.A l e := div_nonneg (hb l hl) hp.le
  change i ∈ insert e (D.basic.erase l) at hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · simpa [Dictionary.pivot] using q
  · have ib := (Finset.mem_erase.mp hi).2
    have ne : i ≠ e := fun eq => he (eq ▸ ib)
    simp only [Dictionary.pivot,if_neg ne]
    apply sub_nonneg.mpr
    by_cases h : 0 < D.A i e
    · rw [mul_comm]
      exact (le_div_iff₀ h).mp (minRatio i ib h)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) q).trans (hb i ib)

theorem pivot_valid (D : Dictionary ι K) {l e : ι} (hv : D.Valid)
    (hl : l ∈ D.basic) (he : e ∉ D.basic) : (D.pivot l e).Valid := by
  have ne : l ≠ e := fun eq => he (eq ▸ hl)
  intro j hj
  change j ∈ insert e (D.basic.erase l) at hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · refine ⟨by simp [Dictionary.pivot,pivotRow],?_⟩
    intro i
    by_cases h : i = j <;> simp [Dictionary.pivot,pivotRow,h]
  · obtain ⟨neL,jb⟩ := Finset.mem_erase.mp hj
    have neE : j ≠ e := fun eq => he (eq ▸ jb)
    refine ⟨by simp [Dictionary.pivot,pivotRow,neL,neE,(hv j jb).1,(hv j jb).2],?_⟩
    intro i
    by_cases h : i = e <;> simp [Dictionary.pivot,pivotRow,neL,neE,h,(hv j jb).2]

theorem pivot_improves_value (D : Dictionary ι K) {l e : ι}
    (hp : 0 < D.A l e) (hb : 0 ≤ D.b l) (hc : 0 < D.c e) :
    D.v ≤ (D.pivot l e).v :=
  le_add_of_nonneg_right (mul_nonneg hc.le (div_nonneg hb hp.le))

def candidates (D : Dictionary ι K) : Finset ι :=
  (Finset.univ \ D.basic).filter fun i => 0 < D.c i

def entering [LinearOrder ι] (D : Dictionary ι K) : Option ι :=
  if h : (candidates D).Nonempty then some ((candidates D).min' h) else none

def exitRows (D : Dictionary ι K) (e : ι) : Finset ι :=
  D.basic.filter fun i => 0 < D.A i e

def ratioKey (D : Dictionary ι K) (e i : ι) : K ×ₗ ι :=
  toLex (D.b i / D.A i e,i)

def leaving [LinearOrder ι] (D : Dictionary ι K) (e : ι) : Option ι :=
  let keys := (exitRows D e).image (ratioKey D e)
  if h : keys.Nonempty then some (ofLex (keys.min' h)).2 else none

theorem entering_ok [LinearOrder ι] {D : Dictionary ι K} {e : ι}
    (h : entering D = some e) : e ∉ D.basic ∧ 0 < D.c e := by
  unfold entering at h
  split at h
  · rename_i hn
    have hm := Finset.min'_mem (candidates D) hn
    cases h
    exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2,(Finset.mem_filter.mp hm).2⟩
  · contradiction

theorem no_entering [LinearOrder ι] {D : Dictionary ι K} (hv : D.Valid)
    (h : entering D = none) (i : ι) : D.c i ≤ 0 := by
  unfold entering at h
  split at h
  · contradiction
  · rename_i empty
    by_cases ib : i ∈ D.basic
    · exact (hv i ib).1.le
    · exact le_of_not_gt (fun pos => empty ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ib⟩,pos⟩⟩)

theorem leaving_ok [LinearOrder ι] {D : Dictionary ι K} {e l : ι}
    (h : leaving D e = some l) :
    l ∈ D.basic ∧ 0 < D.A l e ∧
    ∀ i ∈ D.basic, 0 < D.A i e → D.b l / D.A l e ≤ D.b i / D.A i e := by
  unfold leaving at h
  dsimp only at h
  split at h
  · rename_i nonempty
    let keys := (exitRows D e).image (ratioKey D e)
    have mem : keys.min' nonempty ∈ keys := Finset.min'_mem _ _
    obtain ⟨j,hj,hkey⟩ := Finset.mem_image.mp mem
    have eq : l = j := by
      injection h with h'
      exact h'.symm.trans (congrArg (fun q : K ×ₗ ι => (ofLex q).2) hkey.symm)
    subst l
    obtain ⟨ib,ap⟩ := Finset.mem_filter.mp hj
    refine ⟨ib,ap,fun i hi hp => ?_⟩
    have ki : ratioKey D e i ∈ keys := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hp⟩)
    have bound : ratioKey D e j ≤ ratioKey D e i := by simpa only [hkey] using keys.min'_le _ ki
    rcases Prod.Lex.le_iff.mp bound with lt | ⟨same,_⟩
    · exact lt.le
    · exact same.le
  · contradiction


inductive Result (ι K : Type)
  | fuel (D : Dictionary ι K)
  | optimum (D : Dictionary ι K)
  | unbounded (D : Dictionary ι K) (enter : ι)

def iterate [LinearOrder ι] : ℕ → Dictionary ι K → Result ι K
  | 0, D => .fuel D
  | k+1, D =>
    match entering D with
    | none => .optimum D
    | some e =>
      match leaving D e with
      | none => .unbounded D e
      | some l => iterate k (D.pivot l e)

theorem iterate_optimum [LinearOrder ι] (fuel : ℕ) {D E : Dictionary ι K}
    (hv : D.Valid) (hb : ∀ i ∈ D.basic, 0 ≤ D.b i)
    (h : iterate fuel D = .optimum E) :
    D.Feasible E.basicPoint ∧ ∀ x, D.Feasible x → D.value x ≤ D.value E.basicPoint := by
  induction fuel generalizing D with
  | zero => contradiction
  | succ k ih =>
    rw [iterate] at h
    split at h
    · rename_i henter
      cases h
      exact ⟨basic_feasible E hv hb,fun x hx => basic_optimal E hv (no_entering hv henter) x hx⟩
    · rename_i e henter
      split at h
      · contradiction
      · rename_i l hleave
        obtain ⟨en,_⟩ := entering_ok henter
        obtain ⟨lb,ap,mr⟩ := leaving_ok hleave
        have eq := pivot_equivalent D lb en ap.ne'
        obtain ⟨ef,eo⟩ := ih (pivot_valid D hv lb en) (ratio_feasible D lb en ap hb mr) h
        have old : D.Feasible E.basicPoint := ⟨ef.1,(eq _).mp ef.2⟩
        refine ⟨old,fun x hx => ?_⟩
        have bound := eo x ⟨hx.1,(eq _).mpr hx.2⟩
        rwa [pivot_value D lb en ap.ne' hx.2,pivot_value D lb en ap.ne' old.2] at bound

theorem no_leaving [LinearOrder ι] {D : Dictionary ι K} {e : ι}
    (h : leaving D e = none) (i : ι) (ib : i ∈ D.basic) : D.A i e ≤ 0 := by
  unfold leaving at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i empty
    exact le_of_not_gt fun pos => empty ⟨ratioKey D e i,Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨ib,pos⟩)⟩

/-- If no basic row bounds the entering variable, moving along its column
produces arbitrarily large objectives. -/
theorem dictionary_unbounded (D : Dictionary ι K) {e : ι} (hv : D.Valid)
    (he : e ∉ D.basic) (hc : 0 < D.c e)
    (hb : ∀ i ∈ D.basic, 0 ≤ D.b i) (ha : ∀ i ∈ D.basic, D.A i e ≤ 0) :
    ∀ B : K, ∃ x, D.Feasible x ∧ B < D.value x := by
  intro B
  let t := (max B D.v-D.v+1)/D.c e
  have ht : 0 ≤ t := div_nonneg
    (add_nonneg (sub_nonneg.mpr (le_max_right _ _)) zero_le_one) hc.le
  let x (j : ι) := if j ∈ D.basic then D.b j-D.A j e*t else if j = e then t else 0
  have inner (r : ι → K) (hr : ∀ j ∈ D.basic, r j = 0) : r ⬝ᵥ x = r e*t := by
    unfold dotProduct
    rw [Finset.sum_eq_single e]
    · simp [x,he]
    · intro j _ hj
      by_cases jb : j ∈ D.basic <;> simp [x,jb,hr j,hj]
    · simp
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro j
    by_cases jb : j ∈ D.basic
    · simpa [x,jb] using sub_nonneg.mpr
        ((mul_nonpos_of_nonpos_of_nonneg (ha j jb) ht).trans (hb j jb))
    · by_cases eq : j = e <;> simp [x,jb,eq,ht,he]
  · intro i hi
    rw [inner _ (fun j hj => (hv j hj).2 i)]
    simp [x,hi]
  · rw [Dictionary.value,inner _ (fun j hj => (hv j hj).1)]
    rw [mul_comm (D.c e),show t*D.c e = _ from div_mul_cancel₀ _ hc.ne']
    linarith [le_max_left B D.v]

theorem iterate_unbounded [LinearOrder ι] (k : ℕ) {D E : Dictionary ι K} {e : ι}
    (hv : D.Valid) (hb : ∀ i ∈ D.basic, 0 ≤ D.b i)
    (h : iterate k D = .unbounded E e) :
    ∀ B : K, ∃ x, D.Feasible x ∧ B < D.value x := by
  induction k generalizing D with
  | zero => contradiction
  | succ k ih =>
    rw [iterate] at h
    split at h
    · contradiction
    · rename_i f henter
      obtain ⟨en,pos⟩ := entering_ok henter
      split at h
      · rename_i hleave
        cases h
        exact dictionary_unbounded E hv en pos hb (no_leaving hleave)
      · rename_i l hleave
        obtain ⟨lb,ap,mr⟩ := leaving_ok hleave
        intro B
        obtain ⟨x,fx,vx⟩ := ih (pivot_valid D hv lb en) (ratio_feasible D lb en ap hb mr) h B
        have old := (pivot_equivalent D lb en ap.ne' x).mp fx.2
        rw [pivot_value D lb en ap.ne' old] at vx
        exact ⟨x,⟨fx.1,old⟩,vx⟩

end CLRS.LinearProgramming
