import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith
open Matrix
namespace CLRS.LinearProgramming

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

structure Program (m n K : Type) where
  A : Matrix m n K
  b : m → K
  c : n → K

def Program.Feasible (P : Program m n K) (x : n → K) : Prop :=
  0 ≤ x ∧ P.A *ᵥ x ≤ P.b

def Program.DualFeasible (P : Program m n K) (y : m → K) : Prop :=
  0 ≤ y ∧ P.c ≤ y ᵥ* P.A

def Program.Optimal (P : Program m n K) (x : n → K) : Prop :=
  P.Feasible x ∧ ∀ z, P.Feasible z → P.c ⬝ᵥ z ≤ P.c ⬝ᵥ x

def Program.Slack (P : Program m n K) (x : n → K) (s : m → K) : Prop :=
  0 ≤ x ∧ 0 ≤ s ∧ P.A *ᵥ x + s = P.b

theorem standard_iff_slack (P : Program m n K) (x : n → K) :
    P.Feasible x ↔ ∃! s, P.Slack x s := by
  constructor
  · intro ⟨hx,h⟩
    refine ⟨P.b-P.A *ᵥ x,⟨hx,fun i => sub_nonneg.mpr (h i),?_⟩,?_⟩
    · ext i
      exact add_sub_cancel _ _
    · intro s hs
      ext i
      have e := congrFun hs.2.2 i
      change (P.A *ᵥ x) i + s i = P.b i at e
      exact eq_sub_of_add_eq' e
  · rintro ⟨s,⟨hx,hs,e⟩,_⟩
    refine ⟨hx,fun i => ?_⟩
    have eq := congrFun e i
    change (P.A *ᵥ x) i + s i = P.b i at eq
    rw [← eq]
    exact le_add_of_nonneg_right (hs i)

theorem weak_duality {P : Program m n K} {x : n → K} {y : m → K}
    (hx : P.Feasible x) (hy : P.DualFeasible y) : P.c ⬝ᵥ x ≤ y ⬝ᵥ P.b := by
  calc
    _ ≤ (y ᵥ* P.A) ⬝ᵥ x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (hx.1 i)
    _ = y ⬝ᵥ (P.A *ᵥ x) := (dotProduct_mulVec _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i)

theorem dual_gap (P : Program m n K) (x : n → K) (y : m → K) :
    y ⬝ᵥ P.b - P.c ⬝ᵥ x =
      y ⬝ᵥ (P.b-P.A *ᵥ x) + ((y ᵥ* P.A)-P.c) ⬝ᵥ x := by
  rw [dotProduct_sub,sub_dotProduct,dotProduct_mulVec]
  ring

theorem certificates {P : Program m n K} {x : n → K} {y : m → K}
    (hx : P.Feasible x) (hy : P.DualFeasible y) (eq : P.c ⬝ᵥ x = y ⬝ᵥ P.b) :
    P.Optimal x ∧ ∀ z, P.DualFeasible z → y ⬝ᵥ P.b ≤ z ⬝ᵥ P.b :=
  ⟨⟨hx,fun _ hz => eq ▸ weak_duality hz hy⟩,fun _ hz => eq ▸ weak_duality hx hz⟩

theorem complementary_iff {P : Program m n K} {x : n → K} {y : m → K}
    (hx : P.Feasible x) (hy : P.DualFeasible y) :
    P.c ⬝ᵥ x = y ⬝ᵥ P.b ↔
      (∀ i, y i * (P.b i-(P.A *ᵥ x) i) = 0) ∧
      (∀ j, ((y ᵥ* P.A) j-P.c j) * x j = 0) := by
  have a : ∀ i, 0 ≤ y i * (P.b i - (P.A *ᵥ x) i) :=
    fun i => mul_nonneg (hy.1 i) (sub_nonneg.mpr (hx.2 i))
  have b : ∀ j, 0 ≤ ((y ᵥ* P.A) j-P.c j) * x j :=
    fun j => mul_nonneg (sub_nonneg.mpr (hy.2 j)) (hx.1 j)
  have gap := dual_gap P x y
  unfold dotProduct at gap
  constructor
  · intro eq
    change (∑ i, P.c i * x i) = (∑ i, y i * P.b i) at eq
    simp only [Pi.sub_apply] at gap
    rw [eq,sub_self] at gap
    have na := Finset.sum_nonneg (s := Finset.univ) fun i _ => a i
    have nb := Finset.sum_nonneg (s := Finset.univ) fun j _ => b j
    constructor
    · intro i
      have each := Finset.single_le_sum (fun j _ => a j) (Finset.mem_univ i)
      linarith [a i]
    · intro j
      have each := Finset.single_le_sum (fun i _ => b i) (Finset.mem_univ j)
      linarith [b j]
  · rintro ⟨ha,hb⟩
    simpa [ha,hb] using (sub_eq_zero.mp (gap.trans (by simp [ha,hb]))).symm

end CLRS.LinearProgramming
