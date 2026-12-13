import Linear.RadixCounting
import Mathlib.Tactic.Linarith

/-! # Choosing a chunk size for bit keys -/
namespace CLRS.Linear.Radix

def chooseChunk (n w : ℕ) := min w (Nat.log 2 n)
def chunkBudget (n w r : ℕ) := bitPasses w r * (n + 2^r)

theorem ceil_lower (w r : ℕ) (hr : 0 < r) : w ≤ r * bitPasses w r := by
  have t := Nat.mod_add_div (w+r-1) r
  have u := Nat.mod_lt (w+r-1) hr
  unfold bitPasses
  omega

theorem ceil_upper {w r : ℕ} (hr : 0 < r) (hw : r ≤ w) :
    r * bitPasses w r ≤ 2*w := by
  have t := Nat.mod_add_div (w+r-1) r
  unfold bitPasses
  omega

theorem one_pass {w : ℕ} (hw : 0 < w) : bitPasses w w = 1 := by
  have t := Nat.mod_add_div (w+w-1) w
  have u := Nat.mod_lt (w+w-1) hw
  change (w+w-1)/w = 1
  apply Nat.div_eq_of_lt_le <;> omega

theorem one_plus_le_pow (i : ℕ) : i + 1 ≤ 2^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

theorem above_log {n r : ℕ} (hn : 2 ≤ n) (hr : Nat.log 2 n ≤ r) :
    r*n ≤ 2 * Nat.log 2 n * 2^r := by
  let L := Nat.log 2 n
  let q := r-L
  have lp : 0 < L := Nat.log_pos (by decide) hn
  have h₀ : n ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have h₁ : r ≤ L*(q+1) := by
    have e : L + q = r := by unfold q L at *; omega
    rw [Nat.mul_add,Nat.mul_one,← e]
    simpa only [Nat.add_comm L q] using Nat.add_le_add_right (Nat.le_mul_of_pos_left q lp) L
  have h₂ : r ≤ L*2^q := h₁.trans (Nat.mul_le_mul_left _ (one_plus_le_pow q))
  have eq : L+q = r := by unfold q L at *; omega
  calc
    _ ≤ (L*2^q)*2^(L+1) := Nat.mul_le_mul h₂ h₀
    _ = 2*L*(2^(L+q)) := by rw [Nat.pow_succ,Nat.pow_add]; ring
    _ = _ := by rw [eq]

theorem budget_lower {n w r : ℕ} (hn : 2 ≤ n) (hr : 0 < r) :
    w*n ≤ 2*Nat.log 2 n * chunkBudget n w r := by
  let L := Nat.log 2 n
  have h : w*n ≤ bitPasses w r*(r*n) := by
    simpa only [Nat.mul_comm r (bitPasses w r),Nat.mul_assoc] using
      Nat.mul_le_mul_right n (ceil_lower w r hr)
  have e : r*n ≤ 2*L*(n+2^r) := by
    by_cases h : r ≤ L
    · exact (Nat.mul_le_mul h (Nat.le_add_right n (2^r))).trans (Nat.mul_le_mul_right _ (by omega))
    · exact (above_log hn (by omega)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  apply h.trans
  simpa only [chunkBudget, Nat.mul_assoc,Nat.mul_left_comm (bitPasses w r)] using
    Nat.mul_le_mul_left (bitPasses w r) e

/-- The chapter's chunk-size rule is within a universal factor of every
positive chunk, including the final partially filled chunk. -/
theorem chunk_constant_factor {n w r : ℕ} (hn : 2 ≤ n) (hw : 0 < w) (hr : 0 < r) :
    chunkBudget n w (chooseChunk n w) ≤ 8*chunkBudget n w r := by
  let L := Nat.log 2 n
  have lp : 0 < L := Nat.log_pos (by decide) hn
  have POW : 2^L ≤ n := Nat.pow_log_le_self _ (by omega)
  by_cases h : w ≤ L
  · have H : chooseChunk n w = w := Nat.min_eq_left h
    rw [H,chunkBudget,one_pass hw,Nat.one_mul]
    have f : 2^w ≤ n := (Nat.pow_le_pow_right (by decide) h).trans POW
    have u : n ≤ chunkBudget n w r := by
      have g : 0 < bitPasses w r := by
        have v := ceil_lower w r hr
        by_contra! p
        rw [show bitPasses w r = 0 by omega, Nat.mul_zero] at v
        omega
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ g)
    omega
  · have H : chooseChunk n w = L := Nat.min_eq_right (by omega)
    have z : L*chunkBudget n w L ≤ 4*(w*n) := by
      unfold chunkBudget
      rw [← Nat.mul_assoc]
      have g := Nat.mul_le_mul (ceil_upper lp (by omega : L ≤ w)) (show n+2^L ≤ 2*n by omega)
      exact g.trans_eq (by ring)
    have t := Nat.mul_le_mul_left 4 (budget_lower (r:=r) (w:=w) hn hr)
    have v := z.trans t
    rw [H]
    apply Nat.le_of_mul_le_mul_left _ lp
    exact v.trans_eq (by unfold L; ring)

end CLRS.Linear.Radix
