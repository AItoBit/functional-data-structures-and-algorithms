import PolynomialFFT.Inverse

open scoped BigOperators
namespace CLRS.PolynomialFFT

variable {F : Type} [Field F] {w : F} {n : ℕ}

theorem RootOfOrder.inv (h : RootOfOrder w n) : RootOfOrder w⁻¹ n := by
  refine ⟨by rw [inv_pow,h.period,inv_one],?_⟩
  intro i hi hlt eq
  apply h.shorter i hi hlt
  rw [inv_pow] at eq
  simpa using congrArg Inv.inv eq

private theorem complementary_power (h : RootOfOrder w n) (k : Fin n) :
    w⁻¹ ^ k.val = w^(n-k.val) := by
  have hn : n ≠ 0 := by have := k.isLt; omega
  have nz : w ≠ 0 := by
    intro hz
    have period := h.period
    rw [hz,zero_pow hn] at period
    exact zero_ne_one period
  have e : k.val+(n-k.val) = n := by omega
  have hmul : w^k.val * w^(n-k.val) = 1 := by rw [← pow_add,e,h.period]
  calc
    w⁻¹^k.val = w⁻¹^k.val * (w^k.val*w^(n-k.val)) := by rw [hmul,mul_one]
    _ = _ := by rw [← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz), one_mul]

theorem inverse_as_reciprocal (h : RootOfOrder w n) (a : Fin n → F) (k : Fin n) :
    inverseDFT w a k = dft w⁻¹ a k.val / (n : F) := by
  unfold inverseDFT dft
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul' _ _ (n-k.val),pow_mul' _ _ k.val,complementary_power h k]

theorem dft_inverse (h : RootOfOrder w n) (hn : (n : F) ≠ 0)
    (a : Fin n → F) (k : Fin n) : dft w (inverseDFT w a) k.val = a k := by
  have inv := inverse_dft h.inv hn a k
  rw [inverse_as_reciprocal h.inv,inv_inv] at inv
  rw [show inverseDFT w a = (fun j => dft w⁻¹ a j.val / (n : F)) from
    funext (inverse_as_reciprocal h a)]
  apply Eq.trans _ inv
  unfold dft
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [div_eq_mul_inv,mul_right_comm]

end CLRS.PolynomialFFT
