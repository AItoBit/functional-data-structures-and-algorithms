import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace CLRS.DynamicProgramming.Currency

/-- Composition is multiplicative when no commission is assessed.
The result compares replacement prefixes in the same admissible suffix context. -/
theorem replace_prefix [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (p q suffix : List R)
    (h : p.prod ≤ q.prod) (nonnegative : 0 ≤ suffix.prod) :
    (p ++ suffix).prod ≤ (q ++ suffix).prod := by
  simp only [List.prod_append]
  exact mul_le_mul_of_nonneg_right h nonnegative

theorem replace_strict [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (p q suffix : List R)
    (h : p.prod < q.prod) (positive : 0 < suffix.prod) :
    (p ++ suffix).prod < (q ++ suffix).prod := by
  simp only [List.prod_append]
  exact mul_lt_mul_of_pos_right h positive

def rate100 (i j : Fin 4) : ℤ :=
  if i = 0 ∧ j = 1 then 200
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 300
  else if i = 1 ∧ j = 3 then 200
  else 1

def rate (i j : Fin 4) : ℚ := (rate100 i j : ℚ) / 100

def fee (trades : ℕ) : ℤ :=
  if trades = 2 then 10 else if trades = 4 then 100 else 0

def gross {α R : Type*} [Monoid R] (r : α → α → R) (src : α) : List α → R
  | [] => 1
  | x :: xs => r src x * gross r x xs

def net (route : List (Fin 4)) : ℚ := gross rate 0 route - (fee route.length : ℚ)

def scaled (route : List (Fin 4)) : ℤ :=
  gross rate100 0 route * 100^(4-route.length) - fee route.length * 100^4

theorem gross_scale (src : Fin 4) (route : List (Fin 4)) :
    gross rate src route = ((gross rate100 src route : ℤ) : ℚ) / (100:ℚ)^route.length := by
  induction route generalizing src with
  | nil => simp [gross]
  | cons x xs ih =>
    simp only [gross, rate, ih, Int.cast_mul, List.length_cons, pow_succ]
    rw [div_mul_div_comm, mul_comm (100:ℚ)]

theorem net_scale (route : List (Fin 4)) (h : route.length ≤ 4) :
    (scaled route : ℚ) = net route * (100:ℚ)^4 := by
  unfold scaled net
  rw [gross_scale, sub_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  push_cast
  congr 1
  have hp : (100:ℚ)^4 = (100:ℚ)^route.length * (100:ℚ)^(4-route.length) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [hp, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]


/-- Enumerate walks of exactly k trades ending at the destination. -/
def routes (dst : Fin 4) : ℕ → List (List (Fin 4))
  | 0 => [[dst]]
  | k+1 => (List.finRange 4).flatMap (fun i => (routes dst k).map (i :: ·))

def allowed (dst : Fin 4) := (List.range 4).flatMap (routes dst)

theorem fee_example :
    scaled [1] = 200000000 ∧ scaled [2,1] = -100000000 ∧
      scaled [2,1,3] = 1800000000 ∧ scaled [2,1,3] > scaled [1,3] := by decide

/-- The direct prefix to currency 1 is better in isolation, while the
unique optimal route to currency 3 uses the other prefix. -/
theorem commissions_break_replacement :
    (allowed 3).filter (fun path => decide (1800000000 ≤ scaled path)) = [[2,1,3]] ∧
    scaled [2,1] < scaled [1] := by decide

end CLRS.DynamicProgramming.Currency
