import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! # Ternary decision tree lower bound for cross-color matching -/
namespace CLRS.Linear.Jugs
open Filter Real Asymptotics Finset

abbrev Match (n : ℕ) := Equiv.Perm (Fin n)

inductive Tree (n : ℕ) where
  | leaf (answer : Match n)
  | ask (red blue : Fin n) (less equal greater : Tree n)

variable {n : ℕ}

/-- The red jug i has rank i and the rank of the blue jug j is σ j.
The answer associates each blue index to its matching red index. -/
def eval (σ : Match n) : Tree n → Match n × ℕ
  | .leaf p => (p,0)
  | .ask i j a b c =>
    let z := match compare i.val (σ j).val with
      | .lt => eval σ a
      | .eq => eval σ b
      | .gt => eval σ c
    (z.1,z.2+1)

def reachable : Tree n → ℕ → Finset (Match n)
  | .leaf p, _ => {p}
  | .ask _ _ _ _ _, 0 => ∅
  | .ask _ _ a b c, h+1 => reachable a h ∪ reachable b h ∪ reachable c h

theorem ternary_capacity (D : Tree n) (h : ℕ) : (reachable D h).card ≤ 3^h := by
  induction D generalizing h with
  | leaf p => simp [reachable]; exact Nat.one_le_pow h _ (by decide)
  | ask i j a b c ha hb hc =>
    cases h with
    | zero => simp [reachable]
    | succ h =>
      have x := card_union_le (reachable a h) (reachable b h)
      have y := card_union_le (reachable a h ∪ reachable b h) (reachable c h)
      simp only [reachable,pow_succ,Nat.mul_succ,Nat.mul_one]
      have := ha h; have := hb h; have := hc h
      omega

theorem reachable_eval (σ : Match n) (D : Tree n) (h : ℕ) (u : (eval σ D).2 ≤ h) :
    (eval σ D).1 ∈ reachable D h := by
  induction D generalizing h with
  | leaf p => simp [eval,reachable]
  | ask i j a b c ha hb hc =>
    cases e : compare i.val (σ j).val <;> cases h <;> simp [eval,e,reachable] at u ⊢
    · exact Or.inl (ha _ u)
    · exact Or.inr (Or.inl (hb _ u))
    · exact Or.inr (Or.inr (hc _ u))

theorem factorial_bound (D : Tree n) (h : ℕ)
    (ok : ∀ σ, (eval σ D).1 = σ) (cap : ∀ σ, (eval σ D).2 ≤ h) :
    n.factorial ≤ 3^h := by
  have E : reachable D h = univ := eq_univ_of_forall (fun σ => by
    simpa [ok σ] using reachable_eval σ D h (cap σ))
  simpa [E,Match,Fintype.card_perm] using ternary_capacity D h

theorem log_factorial_bound (n : ℕ) (hn : 9 ≤ n) :
    n * logb 3 n ≤ 6 * logb 3 n.factorial := by
  let m := n / 2
  have hnm : n ≤ 3*m := by unfold m; omega
  have hc' : (m+1)^m ≤ n.factorial := calc
    _ ≤ m.factorial * (m+1)^m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (m+m).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ n.factorial := Nat.factorial_le (by unfold m; omega)
  have hb : (1:ℝ) < 3 := by norm_num
  have a : (n:ℝ) ≤ 3*m := by exact_mod_cast hnm
  have b : (n:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
  have c : ((m:ℝ)+1)^m ≤ n.factorial := by exact_mod_cast hc'
  have e := logb_le_logb_of_le hb (by positivity) b
  have f := logb_le_logb_of_le hb (by positivity) c
  rw [logb_pow,Nat.cast_ofNat] at e
  rw [logb_pow] at f
  have g : 0 ≤ logb 3 n := logb_nonneg hb (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (3*(m:ℝ)) * (2 * logb 3 (m+1)) := mul_le_mul a e g (by positivity)
    _ = 6 * (m * logb 3 (m+1)) := by ring
    _ ≤ 6 * logb 3 n.factorial := by gcongr

/-- Distinct red and blue jugs can realize every relative pairing. A
correct tree whose worst-case depth is h therefore costs Ω(n log n). -/
theorem matching_lower (D : ∀ n : ℕ, Tree n) (h : ℕ → ℕ)
    (ok : ∀ n σ, (eval σ (D n)).1 = σ)
    (cap : ∀ n σ, (eval σ (D n)).2 ≤ h n) :
    (fun n : ℕ => n * logb 3 n) =O[atTop] (fun n => (h n:ℝ)) := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_ge_atTop 9] with n hn
  have e := factorial_bound (D n) (h n) (ok n) (cap n)
  have hb : (1:ℝ) < 3 := by norm_num
  have hi : (n.factorial:ℝ) ≤ (3:ℝ)^h n := by exact_mod_cast e
  have H := logb_le_logb_of_le hb (by positivity) hi
  rw [logb_pow, logb_self_eq_one hb, mul_one] at H
  have g : 0 ≤ logb 3 n := logb_nonneg hb (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact (log_factorial_bound n hn).trans (mul_le_mul_of_nonneg_left H (by norm_num))

end CLRS.Linear.Jugs
