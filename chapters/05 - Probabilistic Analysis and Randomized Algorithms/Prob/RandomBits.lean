import Prob.Retry
import Mathlib.Data.Nat.Log

/-! # Exercises 5.1-2 and 5.1-3

Each trial uses fresh bits. The decoder and bounded runner are executable.
A finite tape can be exhausted. The limits below prove that the probability
of indefinite retries is zero, and give the exact expected bit costs. -/

namespace CLRS.Prob.Bits
open Finset Retry

abbrev Word (k : ℕ) := Fin k → Fin 2

/-- Pack k independent fair bits, most significant bit first. -/
def pack : (k : ℕ) → Word k ≃ Fin (2^k)
  | 0 => Equiv.ofUnique (Word 0) (Fin 1)
  | k+1 =>
    (Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)).symm.trans
      (((Equiv.refl (Fin 2)).prodCongr (pack k)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 k).symm)))

def width (n : ℕ) := Nat.clog 2 n

def accept (n : ℕ) (w : Word (width n)) : Option (Fin n) :=
  let v := pack (width n) w
  if h : v.val < n then some ⟨v.val,h⟩ else none

/-- Inclusive bounds. A singleton interval uses a zero-bit trial. -/
def size (a b : ℤ) := (b-a).toNat + 1
def value (a b : ℤ) (i : Fin (size a b)) : ℤ := a + i.val
def random (a b : ℤ) (_h : a ≤ b) (t : ℕ) (w : Fin t → Word (width (size a b))) :=
  (run (accept (size a b)) t w).map (fun p => (p.1, value a b p.2))

theorem value_range (a b : ℤ) (h : a ≤ b) (i : Fin (size a b)) :
    a ≤ value a b i ∧ value a b i ≤ b := by
  have hi := i.isLt
  unfold value size at *
  omega

theorem range_unique (a b z : ℤ) (hz : a ≤ z ∧ z ≤ b) :
    ∃! i : Fin (size a b), value a b i = z := by
  refine ⟨⟨(z-a).toNat, by unfold size; omega⟩, ?_, ?_⟩
  · simp only [value]; omega
  · intro j hj
    apply Fin.ext
    unfold value at hj
    dsimp; omega

noncomputable section

def fair {k : ℕ} (_ : Word k) : ℝ := 1 / (2:ℝ)^k

theorem fair_product {k : ℕ} (w : Word k) :
    fair w = ∏ _i : Fin k, (1/2:ℝ) := by
  simp [fair, div_pow]

theorem fair_total (k : ℕ) : ∑ w : Word k, fair w = 1 := by
  simp [fair, Word, Fintype.card_fun]

theorem accepted {n : ℕ} (a : Fin n) :
    mass fair (accept n) (some a) = 1 / (2:ℝ)^width n := by
  have t : n ≤ 2 ^ width n := Nat.le_pow_clog (by decide : 1 < 2) n
  let v : Fin (2 ^ width n) := ⟨a.val, a.isLt.trans_le t⟩
  have test (w : Word (width n)) : accept n w = some a ↔ w = (pack (width n)).symm v := by
    rw [← Equiv.apply_eq_iff_eq_symm_apply]
    unfold accept
    dsimp
    split
    · simp [Fin.ext_iff,v]
    · next h =>
      have ne : pack (width n) w ≠ v := by
        intro e
        rw [e] at h
        exact h a.isLt
      simp [ne]
  simp [mass, test, fair]

theorem success (n : ℕ) :
    1 - mass fair (accept n) none = n / (2:ℝ)^width n := by
  have h := total fair (accept n) (fair_total _)
  simp only [accepted, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← mul_one_div (n:ℝ)]
  linarith

theorem retry_range {n : ℕ} (hn : 0 < n) :
    0 ≤ mass fair (accept n) none ∧ mass fair (accept n) none < 1 := by
  constructor
  · apply sum_nonneg
    intro w _
    unfold fair
    split <;> positivity
  · exact sub_pos.mp (by rw [success]; positivity)

theorem uniform {n : ℕ} (i : Fin n) :
    HasSum (first fair (accept n) i) (1 / (n:ℝ)) := by
  obtain ⟨hr,hl⟩ := retry_range (Fin.pos i)
  have h := output fair (accept n) hr hl i
  rw [accepted, success, div_div_div_cancel_right₀ (by positivity)] at h
  exact h

/-- For every integer z in [a,b] the algorithm returns z with this mass. -/
theorem random_uniform (a b z : ℤ) (hz : a ≤ z ∧ z ≤ b) :
    ∃ i : Fin (size a b), value a b i = z ∧
      HasSum (first fair (accept (size a b)) i) (1 / ((b:ℝ)-a+1)) := by
  obtain ⟨i,hi,_⟩ := range_unique a b z hz
  have e : (size a b : ℝ) = (b:ℝ) - a + 1 := by
    unfold size
    rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
  exact ⟨i,hi,e ▸ uniform i⟩

/-- First-success mass expressed directly in terms of the interval runner.
The time stamp records how many whole words were rejected. -/
theorem random_law (a b z : ℤ) (hab : a ≤ b) (hz : a ≤ z ∧ z ≤ b) :
    HasSum (fun t : ℕ => ∑ w : Fin (t+1) → Word (width (size a b)),
      if random a b hab (t+1) w = some (t,z) then ∏ i, fair (w i) else 0)
      (1 / ((b:ℝ)-a+1)) := by
  obtain ⟨i,hi,hu⟩ := range_unique a b z hz
  obtain ⟨j,hj,H⟩ := random_uniform a b z hz
  subst z
  have e : j = i := hu j hj
  subst j
  apply H.congr_fun
  intro t
  unfold first random
  refine sum_congr rfl fun w _ => ?_
  cases run (accept (size a b)) (t+1) w with
  | none => simp
  | some p =>
    rcases p with ⟨s,j⟩
    have hj : value a b j = value a b i ↔ j = i := ⟨hu j, fun h => h ▸ rfl⟩
    simp [hj]

def expectedBits (n : ℕ) : ℝ := width n * (2:ℝ)^width n / n

theorem fair_cost {n : ℕ} (hn : 0 < n) :
    HasSum (fun t => ∑ i, first fair (accept n) i t) 1 ∧
    HasSum (fun t : ℕ => (width n:ℝ)*(t+1) * ∑ i, first fair (accept n) i t) (expectedBits n) := by
  obtain ⟨hr,hl⟩ := retry_range hn
  refine ⟨terminates fair (accept n) (fair_total _) hr hl, ?_⟩
  have h := cost fair (accept n) (fair_total _) hr hl (width n)
  rw [success, div_div_eq_mul_div] at h
  exact h

theorem singleton : expectedBits 1 = 0 := by simp [expectedBits,width]

theorem bit_bounds {n : ℕ} (hn : 1 < n) :
    (width n:ℝ) ≤ expectedBits n ∧ expectedBits n < 2 * (width n:ℝ) := by
  have hk : 0 < width n := Nat.clog_pos (by decide) hn
  have hlo : (n:ℝ) ≤ (2:ℝ)^width n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hhi : 2^width n < 2 * n := by
    have e : 2^width n = 2 * 2^(width n).pred := by
      conv => lhs; rw [← Nat.succ_pred_eq_of_pos hk]
      rw [pow_succ']
    rw [e]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self (by decide) hn) (by decide)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold expectedBits
  constructor
  · exact (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hlo (by positivity))
  · rw [div_lt_iff₀ hp,mul_assoc,mul_left_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hhi) (by positivity)

end
end CLRS.Prob.Bits
