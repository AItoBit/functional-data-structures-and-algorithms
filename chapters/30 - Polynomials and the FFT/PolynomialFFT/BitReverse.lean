import PolynomialFFT.Radix
import Mathlib.Data.Finite.Card

namespace CLRS.PolynomialFFT

/-- Reverse among exactly d binary digits. Strip the most significant
digit, reverse the remaining digits, and append the stripped digit. -/
def bitReverse : (d : ℕ) → Fin (2^d) → Fin (2^d)
  | 0, i => i
  | d+1, i =>
    if h : i.val < 2^d then
      parityIndex (bitReverse d ⟨i.val,h⟩) 0
    else
      parityIndex (bitReverse d ⟨i.val-2^d,by have := i.isLt; omega⟩) 1

abbrev lowerHalf (d : ℕ) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨i.val,by have := i.isLt; rw [pow_succ]; omega⟩

abbrev upperHalf (d : ℕ) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨2^d+i.val,by have := i.isLt; rw [pow_succ]; omega⟩

@[simp] theorem bitReverse_lower (d : ℕ) (i : Fin (2^d)) :
    bitReverse (d+1) (lowerHalf d i) = parityIndex (bitReverse d i) 0 := by
  simp [bitReverse,i.isLt]

@[simp] theorem bitReverse_upper (d : ℕ) (i : Fin (2^d)) :
    bitReverse (d+1) (upperHalf d i) = parityIndex (bitReverse d i) 1 := by
  have hn : ¬2^d+i.val < 2^d := by omega
  have eq : 2^d+i.val-2^d = i.val := by omega
  rw [bitReverse, dif_neg hn]
  exact congrArg (fun j => parityIndex (bitReverse d j) 1) (Fin.ext eq)

theorem bitReverse_parity_val (d : ℕ) (i : Fin (2^d)) (p : Fin 2) :
    (bitReverse (d+1) (parityIndex i p)).val =
      p.val*2^d+(bitReverse d i).val := by
  induction d with
  | zero =>
      have i0 : i.val = 0 := by have := i.isLt; omega
      have pv := p.isLt
      have p01 : p = 0 ∨ p = 1 := by
        by_cases h : p.val = 0
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by omega))
      rcases p01 with rfl | rfl <;> simp [bitReverse,parityIndex_val,i0]
  | succ d ih =>
      by_cases h : i.val < 2^d
      · let j : Fin (2^d) := ⟨i.val,h⟩
        have eq : i = lowerHalf d j := Fin.ext rfl
        rw [eq]
        have sh : parityIndex (lowerHalf d j) p = lowerHalf (d+1) (parityIndex j p) :=
          Fin.ext rfl
        rw [sh,bitReverse_lower,bitReverse_lower,parityIndex_val,ih,parityIndex_val]
        simp only [pow_succ]
        ring
      · let j : Fin (2^d) := ⟨i.val-2^d,by have := i.isLt; omega⟩
        have eq : i = upperHalf d j := Fin.ext (by dsimp [j]; omega)
        rw [eq]
        have sh : parityIndex (upperHalf d j) p = upperHalf (d+1) (parityIndex j p) := by
          apply Fin.ext
          simp only [parityIndex_val]
          change p.val+2*(2^d+j.val) = 2^(d+1)+(p.val+2*j.val)
          rw [pow_succ]
          ring
        rw [sh,bitReverse_upper,bitReverse_upper,parityIndex_val,ih,parityIndex_val]
        simp only [pow_succ]
        ring

theorem bitReverse_involution (d : ℕ) : Function.Involutive (bitReverse d) := by
  induction d with
  | zero => intro i; rfl
  | succ d ih =>
      intro i
      by_cases h : i.val < 2^d
      · let j : Fin (2^d) := ⟨i.val,h⟩
        have eq : i = lowerHalf d j := Fin.ext rfl
        rw [eq,bitReverse_lower]
        apply Fin.ext
        rw [bitReverse_parity_val,ih]
        simp
      · let j : Fin (2^d) := ⟨i.val-2^d,by have := i.isLt; omega⟩
        have eq : i = upperHalf d j := Fin.ext (by dsimp [j]; omega)
        rw [eq,bitReverse_upper]
        apply Fin.ext
        rw [bitReverse_parity_val,ih]
        simp

theorem bitReverse_injective (d : ℕ) : Function.Injective (bitReverse d) :=
  (bitReverse_involution d).injective

theorem bitReverse_bijective (d : ℕ) : Function.Bijective (bitReverse d) :=
  ⟨bitReverse_injective d, Finite.injective_iff_surjective.mp (bitReverse_injective d)⟩

def bitReverseCopy (d : ℕ) (a : Fin (2^d) → R) : Buffer (2^d) R :=
  Buffer.tabulate fun i => a (bitReverse d i)

@[simp] theorem bitReverseCopy_get (d : ℕ) (a : Fin (2^d) → R) (i : Fin (2^d)) :
    (bitReverseCopy d a).get i = a (bitReverse d i) := by simp [bitReverseCopy]

theorem bitReverseCopy_set (d : ℕ) (a : Fin (2^d) → R) (i : Fin (2^d)) :
    (bitReverseCopy d a).get (bitReverse d i) = a i := by
  rw [bitReverseCopy_get,bitReverse_involution]

end CLRS.PolynomialFFT
