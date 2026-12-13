import PolynomialFFT.BitReverse

open scoped BigOperators
namespace CLRS.PolynomialFFT

namespace Frequency

variable {R : Type} [CommRing R]

private theorem dft_halves (d : ℕ) (w : R) (a : Fin (2^(d+1)) → R) (k : ℕ) :
    dft w a k =
      (∑ i : Fin (2^d), a (lowerHalf d i) * w^(i.val*k)) +
      (∑ i : Fin (2^d), a (upperHalf d i) * w^((2^d+i.val)*k)) := by
  let e : (Fin (2^d) ⊕ Fin (2^d)) ≃ Fin (2^(d+1)) :=
    finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega))
  unfold dft
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

theorem even_frequency (d : ℕ) (w : R) (a : Fin (2^(d+1)) → R) (k : ℕ)
    (root : w^(2^d) = -1) :
    dft w a (2*k) = dft (w^2) (fun i => a (lowerHalf d i)+a (upperHalf d i)) k := by
  have shift : w^(2^d*(2*k)) = 1 := by
    rw [pow_mul,root,pow_mul]
    simp
  rw [dft_halves]
  simp only [dft,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_mul,pow_add,shift,one_mul,← pow_mul]
  rw [show 2*(i.val*k) = i.val*(2*k) by ring,add_mul]

theorem odd_frequency (d : ℕ) (w : R) (a : Fin (2^(d+1)) → R) (k : ℕ)
    (root : w^(2^d) = -1) :
    dft w a (1+2*k) =
      dft (w^2) (fun i => w^i.val*(a (lowerHalf d i)-a (upperHalf d i))) k := by
  have shift : w^(2^d*(1+2*k)) = -1 := by
    rw [pow_mul,root,pow_add,pow_mul]
    simp
  rw [dft_halves]
  simp only [dft,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (2^d+i.val)*(1+2*k) = 2^d*(1+2*k)+i.val*(1+2*k) by ring,
    pow_add,shift,neg_one_mul,Nat.mul_add,Nat.mul_one,pow_add,← pow_mul]
  rw [show 2*(i.val*k) = i.val*(2*k) by ring]
  ring

/-- Concatenation preserves the natural frequency ranges of the two branches. -/
def join (d : ℕ) (lo hi : Buffer (2^d) R) : Buffer (2^(d+1)) R :=
  Buffer.tabulate fun k =>
    if h : k.val < 2^d then lo.get ⟨k.val,h⟩
    else hi.get ⟨k.val-2^d,by have := k.isLt; omega⟩

@[simp] theorem join_low (d : ℕ) (lo hi : Buffer (2^d) R) (i : Fin (2^d)) :
    (join d lo hi).get (lowerHalf d i) = lo.get i := by
  simp [join,i.isLt]

@[simp] theorem join_high (d : ℕ) (lo hi : Buffer (2^d) R) (i : Fin (2^d)) :
    (join d lo hi).get (upperHalf d i) = hi.get i := by
  have hn : ¬2^d+i.val < 2^d := by omega
  have eq : 2^d+i.val-2^d = i.val := by omega
  simp only [join,Buffer.get_tabulate,dif_neg hn]
  exact congrArg hi.get (Fin.ext eq)

/-- Decimation in frequency. Natural-order input, bit-reversed output.
The two inputs to the subtransforms are materialized before the calls. -/
def transform : (d : ℕ) → R → (Fin (2^d) → R) → Buffer (2^d) R
  | 0, _, a => Buffer.tabulate a
  | d+1, w, a =>
    let ws := (twiddles w (2^d)).1
    let lo := Buffer.tabulate fun i => a (lowerHalf d i)+a (upperHalf d i)
    let hi := Buffer.tabulate fun i => ws.get i*(a (lowerHalf d i)-a (upperHalf d i))
    join d (transform d (w^2) lo.get) (transform d (w^2) hi.get)

theorem transform_correct (d : ℕ) (w : R) (a : Fin (2^d) → R)
    (root : ∀ t, d = t+1 → w^(2^t) = -1) (k : Fin (2^d)) :
    (transform d w a).get k = dft w a (bitReverse d k).val := by
  induction d generalizing w with
  | zero =>
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    simp [transform,bitReverse,dft,hk,Fin.sum_univ_one]
  | succ d ih =>
    have half := root d rfl
    have subroot : ∀ t, d = t+1 → (w^2)^(2^t) = -1 := by
      intro t ht
      rw [← pow_mul,Nat.mul_comm,← pow_succ,← ht]
      exact half
    let lo := Buffer.tabulate fun i => a (lowerHalf d i)+a (upperHalf d i)
    let hi := Buffer.tabulate fun i =>
      (twiddles w (2^d)).1.get i*(a (lowerHalf d i)-a (upperHalf d i))
    change (join d (transform d (w^2) lo.get) (transform d (w^2) hi.get)).get k = _
    by_cases h : k.val < 2^d
    · let j : Fin (2^d) := ⟨k.val,h⟩
      have eq : k = lowerHalf d j := Fin.ext rfl
      rw [eq,join_low,ih _ _ subroot,bitReverse_lower,parityIndex_val,
        show (0 : Fin 2).val = 0 from rfl,zero_add,even_frequency _ _ _ _ half]
      congr 1
      funext i
      simp [lo]
    · let j : Fin (2^d) := ⟨k.val-2^d,by have := k.isLt; omega⟩
      have eq : k = upperHalf d j := Fin.ext (by dsimp [j]; omega)
      rw [eq,join_high,ih _ _ subroot,bitReverse_upper,parityIndex_val,
        show (1 : Fin 2).val = 1 from rfl,odd_frequency _ _ _ _ half]
      congr 1
      funext i
      simp [hi]

/-- Perform bit reversal at the end of the transform. -/
def fft (d : ℕ) (w : R) (a : Fin (2^d) → R) : Buffer (2^d) R :=
  let out := transform d w a
  bitReverseCopy d out.get

theorem fft_correct (d : ℕ) (w : R) (a : Fin (2^d) → R)
    (root : ∀ t, d = t+1 → w^(2^t) = -1) (k : Fin (2^d)) :
    (fft d w a).get k = dft w a k.val := by
  rw [fft,bitReverseCopy_get,transform_correct _ _ _ root,bitReverse_involution]

end Frequency
end CLRS.PolynomialFFT
