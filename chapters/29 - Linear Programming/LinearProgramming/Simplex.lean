import LinearProgramming.Standard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Matrix
namespace CLRS.LinearProgramming

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

structure Dictionary (ι K : Type) where
  basic : Finset ι
  A : Matrix ι ι K
  b : ι → K
  c : ι → K
  v : K

def Dictionary.Valid (D : Dictionary ι K) : Prop :=
  ∀ j ∈ D.basic, D.c j = 0 ∧ ∀ i, D.A i j = 0

def Dictionary.Satisfies (D : Dictionary ι K) (x : ι → K) : Prop :=
  ∀ i ∈ D.basic, x i = D.b i - D.A i ⬝ᵥ x

def Dictionary.Feasible (D : Dictionary ι K) (x : ι → K) : Prop :=
  0 ≤ x ∧ D.Satisfies x

def Dictionary.value (D : Dictionary ι K) (x : ι → K) := D.v + D.c ⬝ᵥ x

def Dictionary.basicPoint (D : Dictionary ι K) (i : ι) : K :=
  if i ∈ D.basic then D.b i else 0

theorem basic_feasible (D : Dictionary ι K) (hv : D.Valid)
    (hb : ∀ i ∈ D.basic, 0 ≤ D.b i) : D.Feasible D.basicPoint := by
  refine ⟨fun i => ?_,fun i hi => ?_⟩
  · by_cases h : i ∈ D.basic <;> simp [Dictionary.basicPoint,h,hb]
  · have zero : D.A i ⬝ᵥ D.basicPoint = 0 := by
      unfold dotProduct
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ D.basic <;> simp [Dictionary.basicPoint,hj,hv j]
    simp [Dictionary.basicPoint,hi,zero]

theorem basic_optimal (D : Dictionary ι K) (hv : D.Valid)
    (hc : ∀ i, D.c i ≤ 0) (x : ι → K) (hx : D.Feasible x) :
    D.value x ≤ D.value D.basicPoint := by
  have zero : D.c ⬝ᵥ D.basicPoint = 0 := by
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ D.basic <;> simp [Dictionary.basicPoint,hj,hv j]
  unfold Dictionary.value
  rw [zero,add_zero]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (hc i) (hx.1 i))

/-- The normalized row obtained by solving the leaving equation for the entering variable. -/
def pivotRow (D : Dictionary ι K) (l e : ι) : ι → K :=
  fun j => (if j = e then 0 else D.A l j + if j = l then 1 else 0) / D.A l e

def Dictionary.pivot (D : Dictionary ι K) (l e : ι) : Dictionary ι K :=
  let p := pivotRow D l e
  let q := D.b l / D.A l e
  { basic := insert e (D.basic.erase l)
    A := fun i j => if i = e then p j else
      (if j = e then 0 else D.A i j) - D.A i e * p j
    b := fun i => if i = e then q else D.b i - D.A i e * q
    c := fun j => (if j = e then 0 else D.c j) - D.c e * p j
    v := D.v + D.c e * q }

theorem extract_term (row x : ι → K) (e : ι) :
    (fun j => if j = e then 0 else row j) ⬝ᵥ x = row ⬝ᵥ x - row e * x e := by
  have id : (fun j => if j = e then 0 else row j) = row - Pi.single e (row e) := by
    funext j
    by_cases h : j = e <;> simp [h,Pi.single_apply,Ne.symm]
  rw [id,sub_dotProduct,single_dotProduct]

theorem pivot_row_dot (D : Dictionary ι K) {l e : ι} (h : l ≠ e)
    (a : D.A l e ≠ 0) (x : ι → K) :
    pivotRow D l e ⬝ᵥ x = (D.A l ⬝ᵥ x - D.A l e*x e + x l) / D.A l e := by
  have eq : ∀ j, pivotRow D l e j =
      ((if j = e then 0 else D.A l j) + (Pi.single l 1 : ι → K) j) / D.A l e := by
    intro j
    by_cases je : j = e <;> by_cases jl : j = l <;>
      simp_all [pivotRow,Pi.single_apply,Ne.symm]
  unfold dotProduct
  simp_rw [eq,div_eq_mul_inv, mul_right_comm _ (D.A l e)⁻¹, ← Finset.sum_mul]
  change ((fun j => if j = e then 0 else D.A l j) + (Pi.single l 1 : ι → K)) ⬝ᵥ x * (D.A l e)⁻¹ = _
  rw [add_dotProduct,extract_term,single_dotProduct,one_mul]
  rfl

theorem pivot_equivalent (D : Dictionary ι K) {l e : ι} (hl : l ∈ D.basic)
    (he : e ∉ D.basic) (nz : D.A l e ≠ 0) (x : ι → K) :
    (D.pivot l e).Satisfies x ↔ D.Satisfies x := by
  have ne : l ≠ e := fun eq => he (eq ▸ hl)
  have entering :
      x e = D.b l / D.A l e - pivotRow D l e ⬝ᵥ x ↔
      x l = D.b l - D.A l ⬝ᵥ x := by
    rw [pivot_row_dot D ne nz]
    constructor <;> intro eq <;> field_simp [nz] at eq ⊢
    · linear_combination eq
    · linear_combination eq
  have other (i : ι) (ine : i ≠ e)
      (ex : x e = D.b l / D.A l e - pivotRow D l e ⬝ᵥ x) :
      x i = (D.pivot l e).b i - (D.pivot l e).A i ⬝ᵥ x ↔
      x i = D.b i - D.A i ⬝ᵥ x := by
    have row : (D.pivot l e).A i = (fun j => if j = e then 0 else D.A i j) -
        D.A i e • pivotRow D l e := by
      funext j
      simp [Dictionary.pivot,ine]
    rw [row,sub_dotProduct,smul_dotProduct,extract_term]
    simp only [Dictionary.pivot,if_neg ine,smul_eq_mul]
    rw [ex]
    ring_nf
  constructor
  · intro hn
    have ex := hn e (Finset.mem_insert_self _ _)
    simp only [Dictionary.pivot,if_pos rfl] at ex
    intro i hi
    by_cases il : i = l
    · subst i
      exact entering.mp ex
    · exact (other i (fun eq => he (eq ▸ hi)) ex).mp
        (hn i (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨il,hi⟩)))
  · intro ho i hi
    have ex := entering.mpr (ho l hl)
    rcases Finset.mem_insert.mp hi with rfl | rest
    · simpa [Dictionary.pivot] using ex
    · obtain ⟨_,ib⟩ := Finset.mem_erase.mp rest
      exact (other i (fun eq => he (eq ▸ ib)) ex).mpr (ho i ib)

theorem pivot_value (D : Dictionary ι K) {l e : ι} (hl : l ∈ D.basic)
    (he : e ∉ D.basic) (nz : D.A l e ≠ 0) {x : ι → K} (hx : D.Satisfies x) :
    (D.pivot l e).value x = D.value x := by
  have ex : x e = D.b l / D.A l e - pivotRow D l e ⬝ᵥ x :=
    by simpa [Dictionary.pivot] using
      (pivot_equivalent D hl he nz x).mpr hx e (Finset.mem_insert_self _ _)
  have row : (D.pivot l e).c = (fun j => if j = e then 0 else D.c j) -
      D.c e • pivotRow D l e := rfl
  rw [Dictionary.value,row,sub_dotProduct,smul_dotProduct,extract_term,Dictionary.value]
  simp only [Dictionary.pivot,smul_eq_mul]
  rw [ex]
  ring

end CLRS.LinearProgramming
