import LinearProgramming.Standard

open Matrix
namespace CLRS.LinearProgramming

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

/-- A minimum becomes a maximum by negating the objective. -/
theorem negate_min (c x y : n → K) : c ⬝ᵥ x ≤ c ⬝ᵥ y ↔
    (-c) ⬝ᵥ y ≤ (-c) ⬝ᵥ x := by rw [neg_dotProduct,neg_dotProduct,neg_le_neg_iff]

theorem split_free (x : n → K) : ∃ p q : n → K, 0 ≤ p ∧ 0 ≤ q ∧ x = p-q := by
  refine ⟨fun i => max (x i) 0,fun i => max (-x i) 0,
    fun i => le_max_right _ _,fun i => le_max_right _ _,?_⟩
  ext i
  change x i = max (x i) 0 - max (-x i) 0
  by_cases h : 0 ≤ x i
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_sub,neg_neg]

theorem equality_rows (A : Matrix m n K) (x : n → K) (b : m → K) :
    A *ᵥ x = b ↔ A *ᵥ x ≤ b ∧ (-A) *ᵥ x ≤ -b := by
  rw [neg_mulVec]
  exact ⟨fun h => ⟨h.le,fun i => neg_le_neg (h.ge i)⟩,fun h => le_antisymm h.1 (fun i => neg_le_neg_iff.mp (h.2 i))⟩

def Program.dualAsStandard (P : Program m n K) : Program n m K :=
  ⟨-P.Aᵀ,-P.c,-P.b⟩

theorem dual_standard_feasible (P : Program m n K) (y : m → K) :
    P.dualAsStandard.Feasible y ↔ P.DualFeasible y := by
  simp only [Program.dualAsStandard,Program.Feasible,Program.DualFeasible,neg_mulVec,mulVec_transpose]
  exact and_congr_right (fun _ => ⟨fun h i => neg_le_neg_iff.mp (h i),fun h i => neg_le_neg (h i)⟩)

theorem dual_twice (P : Program m n K) : P.dualAsStandard.dualAsStandard = P := by
  cases P
  simp [Program.dualAsStandard]

theorem feasible_ray {P : Program m n K} {x d : n → K} (hx : P.Feasible x)
    (hd : 0 ≤ d) (ad : P.A *ᵥ d ≤ 0) {t : K} (ht : 0 ≤ t) :
    P.Feasible (x + t • d) := by
  refine ⟨fun i => add_nonneg (hx.1 i) (mul_nonneg ht (hd i)),?_⟩
  rw [mulVec_add,mulVec_smul]
  intro i
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (ad i))).trans (hx.2 i)

theorem unbounded_certificate {P : Program m n K} {x d : n → K} (hx : P.Feasible x)
    (hd : 0 ≤ d) (ad : P.A *ᵥ d ≤ 0) (improve : 0 < P.c ⬝ᵥ d) :
    ∀ B : K, ∃ y, P.Feasible y ∧ B < P.c ⬝ᵥ y := by
  intro B
  let t := (max B (P.c ⬝ᵥ x) - P.c ⬝ᵥ x + 1)/(P.c ⬝ᵥ d)
  have ht : 0 ≤ t := div_nonneg
    (add_nonneg (sub_nonneg.mpr (le_max_right _ _)) zero_le_one) improve.le
  refine ⟨x+t • d,feasible_ray hx hd ad ht,?_⟩
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  have e : t*(P.c ⬝ᵥ d) = max B (P.c ⬝ᵥ x) - P.c ⬝ᵥ x + 1 :=
    div_mul_cancel₀ _ improve.ne'
  rw [e]
  linarith [le_max_left B (P.c ⬝ᵥ x)]

/-- A nonnegative combination of the inequalities can certify infeasibility. -/
theorem infeasible_certificate {P : Program m n K} {y : m → K}
    (hy : 0 ≤ y) (ha : 0 ≤ y ᵥ* P.A) (hb : y ⬝ᵥ P.b < 0) :
    ¬ ∃ x, P.Feasible x := by
  rintro ⟨x,hx⟩
  have lo : 0 ≤ (y ᵥ* P.A) ⬝ᵥ x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hx.1 j)
  have hi : y ⬝ᵥ (P.A *ᵥ x) ≤ y ⬝ᵥ P.b :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.2 i) (hy i)
  rw [dotProduct_mulVec] at hi
  exact (not_lt_of_ge (lo.trans hi)) hb

end CLRS.LinearProgramming
