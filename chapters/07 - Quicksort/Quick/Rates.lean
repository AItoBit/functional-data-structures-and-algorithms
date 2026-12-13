import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Comparison counts in quicksort split trees -/
namespace CLRS.Quick.Rates
open Real Asymptotics Filter

/-- Each pivot is a node. Empty subproblems are external leaves. -/
inductive Tree where
  | empty
  | split (left right : Tree)
  deriving Repr

def size : Tree → ℕ
  | .empty => 0
  | .split l r => size l + size r + 1

def cost : Tree → ℕ
  | .empty => 0
  | .split l r => cost l + cost r + (size l + size r)

def chain : ℕ → Tree
  | 0 => .empty
  | n+1 => .split (chain n) .empty

@[simp] theorem chain_size (n : ℕ) : size (chain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain,size,ih]

theorem chain_step (n : ℕ) : cost (chain (n+1)) = cost (chain n) + n := by
  simp [chain,cost,size]

theorem chain_cost (n : ℕ) : 2 * cost (chain n) = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain_step]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.succ_sub_one] at ih ⊢
      nlinarith

/-- Exercise 7.4-3, including equality exactly at an endpoint. -/
theorem square_split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 + b^2 ≤ (a+b)^2 ∧
      (a^2 + b^2 = (a+b)^2 ↔ a = 0 ∨ b = 0) := by
  refine ⟨by nlinarith [mul_nonneg ha hb],?_⟩
  constructor
  · intro h
    exact mul_eq_zero.mp (show a*b = 0 by nlinarith)
  · rintro (rfl | rfl) <;> ring

/-- The chain attains the largest comparison count of any split history. -/
theorem upper (t : Tree) : 2 * cost t ≤ size t * (size t - 1) := by
  induction t with
  | empty => rfl
  | split l r hl hr =>
    simp only [cost,size,Nat.add_sub_cancel]
    have hl' : 2 * cost l + size l ≤ size l * size l := by
      cases h : size l with
      | zero => rw [h] at hl; omega
      | succ d =>
        rw [h] at hl
        simp only [Nat.succ_sub_one] at hl
        nlinarith
    have hr' : 2 * cost r + size r ≤ size r * size r := by
      cases h : size r with
      | zero => rw [h] at hr; omega
      | succ d =>
        rw [h] at hr
        simp only [Nat.succ_sub_one] at hr
        nlinarith
    nlinarith [Nat.zero_le (size l * size r)]

theorem max_attained (n : ℕ) :
    (∀ t, size t = n → cost t ≤ cost (chain n)) ∧ size (chain n) = n := by
  refine ⟨?_,chain_size n⟩
  intro t ht
  have hh := upper t
  rw [ht,← chain_cost] at hh
  omega

private theorem split_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+b)*log (a+b) ≤ a*log a + b*log b + (a+b)*log 2 := by
  obtain ⟨_,H⟩ := convexOn_mul_log
  have H := H (x:=a) (show a ∈ Set.Ici 0 from ha.le) (y:=b) (show b ∈ Set.Ici 0 from hb.le)
    (a:=(1:ℝ)/2) (b:=(1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)
  change (1/2*a+1/2*b)*log (1/2*a+1/2*b) ≤ 1/2*(a*log a)+1/2*(b*log b) at H
  rw [show (1:ℝ)/2*a+1/2*b = (a+b)/2 by ring, log_div (by positivity) (by norm_num)] at H
  linarith

/-- External path length is comparison count plus twice the node count.
The comparison count dominates the entropy of the external leaves. -/
theorem entropy (t : Tree) :
    ((size t:ℝ)+1) * log ((size t:ℝ)+1) ≤ (cost t + 2*size t : ℝ) * log 2 := by
  induction t with
  | empty => simp [size,cost]
  | split l r il ir =>
    have H := split_entropy (a:=(size l:ℝ)+1) (b:=(size r:ℝ)+1)
      (by positivity) (by positivity)
    simp only [size,cost,Nat.cast_add,Nat.cast_one]
    rw [show (size l:ℝ)+size r+1+1 = (size l+1)+(size r+1) by ring]
    linarith only [H, il, ir]

/-- Every split history, including a best-case one, needs logarithmic
work per key for sufficiently large inputs. -/
theorem best_lower (t : Tree) (hn : 64 ≤ size t) :
    (size t:ℝ) * log (size t) ≤ 2 * log 2 * cost t := by
  have h64 : (64:ℝ) ≤ size t := by exact_mod_cast hn
  have hlog : 4 * log 2 ≤ log (size t:ℝ) := by
    have H := log_le_log (show (0:ℝ)<16 by norm_num) (show (16:ℝ) ≤ size t by linarith)
    rw [show (16:ℝ)=2^4 by norm_num,log_pow] at H
    simpa using H
  have hlog2 := log_pos (show (1:ℝ)<2 by norm_num)
  have he := entropy t
  have hb : 0 ≤ log (size t:ℝ) := by linarith
  have hc := log_le_log (by linarith : 0 < (size t:ℝ)) (by linarith : (size t:ℝ) ≤ size t+1)
  have hd := mul_le_mul (show (size t:ℝ) ≤ size t+1 by linarith) hc hb (by positivity)
  have h := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ size t by positivity)
  nlinarith only [he, hd, h]

end CLRS.Quick.Rates
