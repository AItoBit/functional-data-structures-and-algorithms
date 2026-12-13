import PolynomialFFT.DFT
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace CLRS.PolynomialFFT

/-- Root of order exactly n, expressed by its period and absence of shorter positive periods. -/
structure RootOfOrder {R : Type} [Monoid R] (w : R) (n : ℕ) : Prop where
  period : w^n = 1
  shorter : ∀ i, 0 < i → i < n → w^i ≠ 1

variable {R : Type} [Field R] {n : ℕ} {w : R}

def inverseDFT (w : R) (b : Fin n → R) (k : Fin n) : R :=
  (∑ j : Fin n, b j * w^(j.val*(n-k.val))) / (n : R)

theorem geometric_zero (x : R) (h : x^n = 1) (hx : x ≠ 1) :
    ∑ j : Fin n, x^j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have e := geom_sum_mul x n
  rw [h,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hx)

theorem power_sum (root : RootOfOrder w n) (i k : Fin n) :
    ∑ j : Fin n, w^(j.val*(i.val+(n-k.val))) = if i=k then (n : R) else 0 := by
  split
  · rename_i eq
    subst i
    have e : k.val+(n-k.val) = n := by omega
    simp [e,pow_mul',root.period]
  · rename_i neq
    have hv : i.val ≠ k.val := fun e => neq (Fin.ext e)
    let e := if k.val ≤ i.val then i.val-k.val else i.val+(n-k.val)
    have ep : 0 < e := by dsimp [e]; split <;> omega
    have en : e < n := by dsimp [e]; split <;> omega
    have power : w^(i.val+(n-k.val)) = w^e := by
      dsimp [e]
      split
      · have eq : i.val+(n-k.val) = n+(i.val-k.val) := by omega
        rw [eq,pow_add,root.period,one_mul]
      · rfl
    simp only [pow_mul' w _ (i.val+(n-k.val)),power]
    apply geometric_zero
    · rw [← pow_mul, Nat.mul_comm e n, pow_mul, root.period, one_pow]
    · exact root.shorter e ep en

theorem inverse_dft (root : RootOfOrder w n) (hn : (n : R) ≠ 0) (a : Fin n → R)
    (k : Fin n) : inverseDFT w (fun j => dft w a j.val) k = a k := by
  unfold inverseDFT dft
  have convert (j : Fin n) :
      (∑ i : Fin n, a i*w^(i.val*j.val))*w^(j.val*(n-k.val)) =
        ∑ i : Fin n, a i*w^(j.val*(i.val+(n-k.val))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_add]
    congr 2
    rw [Nat.mul_add,Nat.mul_comm i.val j.val]
  simp_rw [convert]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,power_sum root,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact mul_div_cancel_right₀ _ hn

end CLRS.PolynomialFFT
