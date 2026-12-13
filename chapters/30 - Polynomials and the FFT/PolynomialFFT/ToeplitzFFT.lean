import PolynomialFFT.Radix
import PolynomialFFT.Representation
import PolynomialFFT.Applications
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log

open scoped BigOperators
open Polynomial

namespace CLRS.PolynomialFFT

section ToeplitzVector

variable {F : Type} [Field F] {n : ℕ}

private noncomputable def polyFn (f : Fin n → F) : F[X] :=
  ofCoeffs (List.ofFn f)

private theorem coeff_polyFn (f : Fin n → F) (i : ℕ) :
    (polyFn f).coeff i = if h : i < n then f ⟨i,h⟩ else 0 := by
  simp only [polyFn,coeff_ofCoeffs,List.getD,List.getElem?_ofFn]
  split <;> rfl

private theorem degree_polyFn (f : Fin n → F) : (polyFn f).natDegree ≤ n-1 := by
  by_cases h : polyFn f = 0
  · simp [h]
  · have lt := (natDegree_lt_iff_degree_lt h).mpr
      (by simpa [polyFn] using degree_ofCoeffs_lt (List.ofFn f))
    omega

/-- Shift the diagonal offsets by n−1 to make them nonnegative. -/
def diagonalCoeffs (d : ℤ → F) (n : ℕ) (j : Fin (2*n-1)) : F :=
  d ((j.val : ℤ)-((n-1 : ℕ) : ℤ))

private theorem toeplitz_vector_coefficient (d : ℤ → F) (x : Fin n → F) (i : Fin n) :
    (polyFn (diagonalCoeffs d n) * polyFn x).coeff (i.val+(n-1)) =
      ∑ j : Fin n, toeplitz d i.val j.val * x j := by
  have hn : 0 < n := by have := i.isLt; omega
  let k := i.val+(n-1)
  have subset : Finset.range n ⊆ Finset.range (k+1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    dsimp [k]; omega
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ j ∈ Finset.range (k+1), (polyFn x).coeff j *
    (polyFn (diagonalCoeffs d n)).coeff (k-j)) = _
  rw [← Finset.sum_subset subset (f := fun j => (polyFn x).coeff j *
    (polyFn (diagonalCoeffs d n)).coeff (k-j))]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have jn := j.isLt
    have jk : j.val ≤ k := by dsimp [k]; omega
    have kb : k-j.val < 2*n-1 := by dsimp [k]; have := i.isLt; omega
    rw [coeff_polyFn,coeff_polyFn,dif_pos jn,dif_pos kb]
    simp only [diagonalCoeffs,toeplitz]
    rw [mul_comm]
    congr 2
    rw [Int.ofNat_sub jk, Int.ofNat_add]
    ring
  · intro j _ hj
    rw [coeff_polyFn,dif_neg (fun h => hj (Finset.mem_range.mpr h)),zero_mul]

/-- Pad to the transform length, multiply by FFT, and extract the n coefficients
that implement the Toeplitz-vector product. -/
def toeplitzFFT (k : ℕ) (w : F) (d : ℤ → F) (x : Fin n → F)
    (pad : 3*n-2 ≤ 2^k) : Buffer n F :=
  let out := multiplyFFT k w
    (fun j => if h : j.val < 2*n-1 then diagonalCoeffs d n ⟨j.val,h⟩ else 0)
    (fun j => if h : j.val < n then x ⟨j.val,h⟩ else 0)
  Buffer.tabulate fun i =>
    out.get ⟨i.val+(n-1),by have := i.isLt; omega⟩

theorem toeplitzFFT_correct (k : ℕ) {w : F} (root : RootOfOrder w (2^k))
    (nz : ((2^k : ℕ) : F) ≠ 0) (d : ℤ → F) (x : Fin n → F)
    (pad : 3*n-2 ≤ 2^k) (i : Fin n) :
    (toeplitzFFT k w d x pad).get i = ∑ j : Fin n, toeplitz d i.val j.val * x j := by
  simp only [toeplitzFFT,Buffer.get_tabulate]
  simp_rw [← coeff_polyFn (diagonalCoeffs d n), ← coeff_polyFn x]
  have dp := degree_polyFn (diagonalCoeffs d n)
  have dx := degree_polyFn x
  have hn : 0 < n := by have := i.isLt; omega
  have dprod := padded_product_degree (polyFn (diagonalCoeffs d n)) (polyFn x)
    (show (polyFn (diagonalCoeffs d n)).natDegree + (polyFn x).natDegree < 2^k by omega)
  rw [multiplyFFT_correct k root nz _ _ (by omega) (by omega) dprod]
  exact toeplitz_vector_coefficient d x i

/-- A column-major output, computing one Toeplitz-vector product per column. -/
def toeplitzMatrixFFT (n k : ℕ) (w : F) (a b : ℤ → F) (pad : 3*n-2 ≤ 2^k) :
    Buffer n (Buffer n F) :=
  Buffer.tabulate fun j =>
    toeplitzFFT k w a (fun i => toeplitz b i.val j.val) pad

theorem toeplitzMatrixFFT_correct (k : ℕ) {w : F} (root : RootOfOrder w (2^k))
    (nz : ((2^k : ℕ) : F) ≠ 0) (a b : ℤ → F) (pad : 3*n-2 ≤ 2^k) (i j : Fin n) :
    ((toeplitzMatrixFFT n k w a b pad).get j).get i =
      ∑ t : Fin n, toeplitz a i.val t.val * toeplitz b t.val j.val := by
  simp only [toeplitzMatrixFFT,Buffer.get_tabulate]
  exact toeplitzFFT_correct k root nz a _ pad i

end ToeplitzVector

/-- Choose the smallest dyadic transform length large enough for the convolution. -/
def toeplitzLevels (n : ℕ) : ℕ := Nat.clog 2 (3*n-2)

theorem toeplitz_pad (n : ℕ) : 3*n-2 ≤ 2^toeplitzLevels n :=
  Nat.le_pow_clog (by decide) _

theorem toeplitz_length_bound {n : ℕ} (hn : 0 < n) :
    2^toeplitzLevels n ≤ 6*n := by
  by_cases h : n = 1
  · subst n
    norm_num [toeplitzLevels,Nat.clog_one_right]
  · have hx : 1 < 3*n-2 := by omega
    have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx
    have hp : 0 < toeplitzLevels n := Nat.clog_pos (by decide) hx
    have heq : toeplitzLevels n = (toeplitzLevels n).pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
    calc
      _ = 2^(toeplitzLevels n).pred * 2 := by
        rw [← pow_succ,← heq]
      _ ≤ _ := by change 2^(toeplitzLevels n).pred < 3*n-2 at hh; omega

theorem toeplitz_levels_bound (n : ℕ) : toeplitzLevels n ≤ Nat.clog 2 n + 2 := by
  unfold toeplitzLevels
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  have p := Nat.le_pow_clog (by decide : 1 < 2) n
  rw [pow_add]
  change 3*n-2 ≤ (2^Nat.clog 2 n)*4
  omega

/-- Arithmetic work for the vector product with minimal dyadic padding.
Only the transform arithmetic is charged; embedding and extraction are copies. -/
theorem toeplitz_vector_work {n : ℕ} (hn : 0 < n) :
    multiplicationWork (toeplitzLevels n) ≤ (6*Nat.clog 2 n + 17)*(6*n) := by
  apply (multiplicationWork_bound _).trans
  apply Nat.mul_le_mul _ (toeplitz_length_bound hn)
  have := toeplitz_levels_bound n
  omega

theorem toeplitz_matrix_work {n : ℕ} (hn : 0 < n) :
    n*multiplicationWork (toeplitzLevels n) ≤ n*((6*Nat.clog 2 n + 17)*(6*n)) :=
  Nat.mul_le_mul_left n (toeplitz_vector_work hn)

/-- The superdiagonal and subdiagonal shift matrices are both Toeplitz.
Their product has unequal diagonal entries. -/
theorem toeplitz_product_not_closed :
    ∃ a b : ℤ → ℤ, ¬ ∃ d : ℤ → ℤ, ∀ i j : Fin 2,
      (∑ k : Fin 2, toeplitz a i.val k.val * toeplitz b k.val j.val) =
        toeplitz d i.val j.val := by
  refine ⟨fun i => if i = -1 then 1 else 0,fun i => if i = 1 then 1 else 0,?_⟩
  rintro ⟨d,h⟩
  have h0 := h 0 0
  have h1 := h 1 1
  norm_num [toeplitz,Fin.sum_univ_two] at h0 h1
  omega

end CLRS.PolynomialFFT
