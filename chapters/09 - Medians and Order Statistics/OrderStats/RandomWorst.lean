import OrderStats.RandomLoop
import Quick.CoreCases
import Quick.CoreMean

/-! # Exact quadratic worst-case witness -/

namespace CLRS.OrderStats.RandomSelect

open CLRS.Quick.Core

/-- An ascending input, with the largest remaining key chosen at every step,
achieves the general quadratic comparison bound even for minimum selection. -/
theorem ascending_worst {α : Type*} [LinearOrder α] (A : Arr α)
    (mono : Monotone A) (p : ℕ) (hp : 0 < p) (m : ℕ) :
    (run lastPivot p p (p+m) A).1 = A ∧
    2 * (run lastPivot p p (p+m) A).2 = twicePairs (m+1) := by
  induction m with
  | zero => simp [run, twicePairs]
  | succ m ih =>
    have pr : p ≤ p+(m+1) := by omega
    have lt : p < p+(m+1) := by omega
    have part : randomPartition p (p+(m+1)) A
        (select lastPivot p (p+(m+1)) A pr) = (p+(m+1),A) := by
      rw [randomPartition_last p (p+(m+1)) A pr]
      exact partition_max_last _ _ _ pr (fun _ _ h => mono h)
    rw [run, dif_pos ⟨hp,lt⟩]
    dsimp only [letFun]
    rw [part]
    simp only [Prod.fst, Prod.snd, if_pos lt]
    rw [show p+(m+1)-1 = p+m by omega, ih.1]
    rw [twicePairs_succ, show p+(m+1)-p = m+1 by omega]
    exact ⟨rfl, by have H := ih.2; omega⟩

/-- For every positive size, distinct keys attain the bound. Together with
`comparisons_upper`, this gives the exact worst case on that size. -/
theorem worst_case_attained (n : ℕ) (hn : 0 < n) :
    ∃ (A : Arr ℕ) (choose : Strategy (α := ℕ)),
      DistinctOn 1 n A ∧
      selectKey choose 1 n 1 A = 1 ∧
      2 * (run choose 1 1 n A).2 = n*(n-1) := by
  obtain ⟨eq, count⟩ :=
    ascending_worst (id : Arr ℕ) (fun _ _ h => h) 1 (by decide) (n-1)
  have size : 1 + (n-1) = n := by omega
  have countSize : n-1+1 = n := by omega
  rw [size] at eq count
  rw [countSize] at count
  refine ⟨id, lastPivot, fun _ _ _ _ h => h, ?_, count⟩
  simp [selectKey, eq]

end CLRS.OrderStats.RandomSelect
