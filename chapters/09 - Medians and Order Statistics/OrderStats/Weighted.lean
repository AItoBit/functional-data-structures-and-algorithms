import Mathlib.Data.List.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weighted lower medians

Records carry an independent coordinate and weight. Conditioning on a region means
summing only the selected weights. Positive weights give the chapter's lower
median at half the total, while the algorithms also handle zero weights.
-/
namespace CLRS.OrderStats.Weighted

open List
variable {α β : Type*}

def mass (w : α → ℝ) (xs : List α) : ℝ := (xs.map w).sum
def part (w : α → ℝ) (p : α → Bool) (xs : List α) : ℝ := mass w (xs.filter p)

variable [LinearOrder β]

noncomputable def low (key : α → β) (w : α → ℝ) (xs : List α) (x : β) :=
  part w (fun a => decide (key a < x)) xs

noncomputable def upto (key : α → β) (w : α → ℝ) (xs : List α) (x : β) :=
  part w (fun a => decide (key a ≤ x)) xs

noncomputable def high (key : α → β) (w : α → ℝ) (xs : List α) (x : β) :=
  part w (fun a => decide (x < key a)) xs

def Crosses (key : α → β) (w : α → ℝ) (xs : List α) (t : ℝ) (x : β) : Prop :=
  low key w xs x < t ∧ t ≤ upto key w xs x

def LowerMedian (key : α → β) (w : α → ℝ) (xs : List α) (x : β) : Prop :=
  Crosses key w xs (mass w xs / 2) x

theorem mass_perm {xs ys : List α} (w : α → ℝ) (h : xs.Perm ys) :
    mass w xs = mass w ys := (h.map w).sum_eq

@[simp] theorem mass_nil (w : α → ℝ) : mass w [] = 0 := rfl
@[simp] theorem mass_cons (w : α → ℝ) (a : α) (xs : List α) :
    mass w (a::xs) = w a + mass w xs := rfl

theorem mass_nonneg {w : α → ℝ} {xs : List α} (h : ∀ a ∈ xs, 0 ≤ w a) :
    0 ≤ mass w xs := by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact h a ha

theorem mass_pos {w : α → ℝ} {xs : List α} (h : ∀ a ∈ xs, 0 < w a) (hn : xs ≠ []) :
    0 < mass w xs := by
  apply List.sum_pos
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact h a ha
  · simpa

theorem part_perm {xs ys : List α} (w : α → ℝ) (p : α → Bool) (h : xs.Perm ys) :
    part w p xs = part w p ys := mass_perm w (h.filter p)

theorem part_cons (w : α → ℝ) (p : α → Bool) (a : α) (xs : List α) :
    part w p (a::xs) = (if p a then w a else 0) + part w p xs := by
  cases h : p a <;> simp [part, List.filter_cons,h]

theorem part_eq_mass (w : α → ℝ) {p : α → Bool} {xs : List α}
    (h : ∀ a ∈ xs, p a = true) : part w p xs = mass w xs := by
  rw [part, List.filter_eq_self.mpr h]

theorem part_zero (w : α → ℝ) {p : α → Bool} {xs : List α}
    (h : ∀ a ∈ xs, p a = false) : part w p xs = 0 := by
  rw [part, List.filter_eq_nil_iff.mpr (fun a ha => by simp [h a ha])]
  rfl

theorem part_mono (w : α → ℝ) (p q : α → Bool) {xs : List α}
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hp : ∀ a ∈ xs, p a = true → q a = true) :
    part w p xs ≤ part w q xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [part_cons,part_cons]
    have h := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    apply add_le_add _ h
    cases e : p a
    · simp [e, apply_ite (fun x : ℝ => 0 ≤ x), hw a (by simp)]
    · simp [e,hp a (by simp) e]

theorem part_compl (w : α → ℝ) (p : α → Bool) (xs : List α) :
    part w p xs + part w (fun a => !p a) xs = mass w xs := by
  induction xs with
  | nil => simp [part]
  | cons a xs ih =>
    rw [part_cons,part_cons,mass_cons]
    cases e : p a <;> simp [e] <;> linarith

theorem upto_add_high (key : α → β) (w : α → ℝ) (xs : List α) (x : β) :
    upto key w xs x + high key w xs x = mass w xs := by
  have E : (fun a => !decide (key a ≤ x)) = (fun a => decide (x < key a)) := by
    funext a
    by_cases h : key a ≤ x <;> simp [h,lt_of_not_ge,not_lt.mpr]
  simpa only [upto,high,E] using part_compl w (fun a => decide (key a ≤ x)) xs

/-- This reproduces the two inequalities in the chapter for unit total mass. -/
theorem normalized (key : α → β) (w : α → ℝ) (xs : List α) (x : β) (h : mass w xs = 1) :
    LowerMedian key w xs x ↔ low key w xs x < 1/2 ∧ high key w xs x ≤ 1/2 := by
  unfold LowerMedian Crosses
  rw [h]
  have e := upto_add_high key w xs x
  rw [h] at e
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,by linarith⟩
  · rintro ⟨a,b⟩
    exact ⟨a,by linarith⟩

/-- The order-statistic condition at the lower central rank. -/
def OrdinaryLower (key : α → β) (xs : List α) (x : β) : Prop :=
  2 * (xs.filter fun a => decide (key a < x)).length < xs.length ∧
  xs.length ≤ 2 * (xs.filter fun a => decide (key a ≤ x)).length

theorem constant_mass (xs : List α) (c : ℝ) : mass (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [mass_cons,ih,List.length_cons,Nat.cast_succ]; ring

/-- Part (a). Equal weights 1/n recover the ordinary lower median. -/
theorem uniform (key : α → β) (xs : List α) (x : β) (hn : xs ≠ []) :
    LowerMedian key (fun _ => 1/(xs.length:ℝ)) xs x ↔ OrdinaryLower key xs x := by
  have h : (0:ℝ) < xs.length := by exact_mod_cast List.length_pos_iff.mpr hn
  unfold LowerMedian Crosses low upto part OrdinaryLower
  simp only [constant_mass, mul_one_div, div_self h.ne']
  rw [div_lt_iff₀ h, le_div_iff₀ h]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by exact_mod_cast (show 2*((xs.filter (fun a => decide (key a < x))).length:ℝ) < xs.length by linarith),
      by exact_mod_cast (show (xs.length:ℝ) ≤ 2*((xs.filter (fun a => decide (key a ≤ x))).length:ℝ) by linarith)⟩
  · rintro ⟨a,b⟩
    have a' : 2*((xs.filter (fun a => decide (key a < x))).length:ℝ) < xs.length := by exact_mod_cast a
    have b' : (xs.length:ℝ) ≤ 2*((xs.filter (fun a => decide (key a ≤ x))).length:ℝ) := by exact_mod_cast b
    exact ⟨by linarith,by linarith⟩

theorem unique {key : α → β} {w : α → ℝ} {xs : List α} {x y : β} {t : ℝ}
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hx : Crosses key w xs t x) (hy : Crosses key w xs t y) : x = y := by
  have no_lt (x y : β) (hx : Crosses key w xs t x) (hy : Crosses key w xs t y) (h : x < y) : False := by
    have H : upto key w xs x ≤ low key w xs y :=
      part_mono w _ _ hw (fun a _ e => by simp only [decide_eq_true_eq] at e ⊢; exact e.trans_lt h)
    exact (not_lt_of_ge hx.2) (H.trans_lt hy.1)
  exact le_antisymm (le_of_not_gt (no_lt y x hy hx)) (le_of_not_gt (no_lt x y hx hy))

end CLRS.OrderStats.Weighted
