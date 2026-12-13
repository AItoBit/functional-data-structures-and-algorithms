import OrderStats.WeightedSort

/-! # Weighted post-office locations -/
namespace CLRS.OrderStats.Weighted

variable {α : Type*}

def loss (key w : α → ℝ) (xs : List α) (x : ℝ) : ℝ :=
  mass (fun a => w a * |x-key a|) xs

theorem signed_mass (w : α → ℝ) (p : α → Bool) (xs : List α) (d : ℝ) :
    mass (fun a => if p a then d*w a else -(d*w a)) xs =
      d*(2*part w p xs - mass w xs) := by
  induction xs with
  | nil => simp [part]
  | cons a xs ih =>
    rw [mass_cons,ih,part_cons,mass_cons]
    cases h:p a <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> ring

theorem mass_add (f g : α → ℝ) (xs : List α) :
    mass (fun a => f a + g a) xs = mass f xs + mass g xs := List.sum_map_add

private theorem directional (key w : α → ℝ) (xs : List α) (p : α → Bool) (x y d : ℝ)
    (h : ∀ a ∈ xs, (if p a then d*w a else -(d*w a)) + w a*|x-key a| ≤ w a*|y-key a|) :
    loss key w xs x + d*(2*part w p xs-mass w xs) ≤ loss key w xs y := by
  rw [← signed_mass,add_comm]
  unfold loss
  rw [← mass_add]
  exact List.sum_le_sum h

theorem increase_right (key w : α → ℝ) (xs : List α) {x y : ℝ} (h : x ≤ y)
    (hw : ∀ a ∈ xs, 0 ≤ w a) :
    loss key w xs x + (y-x)*(2*upto key w xs x-mass w xs) ≤ loss key w xs y := by
  apply directional key w xs (fun a => decide (key a ≤ x))
  intro a ha
  by_cases hx : key a ≤ x
  · rw [if_pos (decide_eq_true hx),abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hx.trans h))]
    nlinarith
  · rw [if_neg (by simp [hx])]
    have e := abs_sub_le x y (key a)
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at e
    have H := mul_le_mul_of_nonneg_left e (hw a ha)
    nlinarith

theorem increase_left (key w : α → ℝ) (xs : List α) {x y : ℝ} (h : y ≤ x)
    (hw : ∀ a ∈ xs, 0 ≤ w a) :
    loss key w xs x + (x-y)*(mass w xs-2*low key w xs x) ≤ loss key w xs y := by
  let p := fun a => !decide (key a < x)
  have he := part_compl w (fun a => decide (key a < x)) xs
  have E : 2*part w p xs-mass w xs = mass w xs-2*low key w xs x := by
    change 2*part w p xs-mass w xs = mass w xs-2*part w (fun a => decide (key a < x)) xs
    change part w (fun a => decide (key a < x)) xs + part w p xs = mass w xs at he
    linarith
  rw [← E]
  apply directional key w xs p
  intro a ha
  by_cases hx : key a < x
  · simp only [p,hx,decide_true,Bool.not_true,Bool.false_eq_true,if_false]
    have e := abs_sub_le x y (key a)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at e
    have H := mul_le_mul_of_nonneg_left e (hw a ha)
    nlinarith
  · simp only [p,hx,decide_false,Bool.not_false,if_true]
    have e := le_of_not_gt hx
    rw [abs_of_nonpos (sub_nonpos.mpr e),abs_of_nonpos (sub_nonpos.mpr (h.trans e))]
    nlinarith

/-- Part (d). A lower weighted median minimizes weighted absolute distance
over every real candidate, including candidates outside the input. -/
theorem one_dimensional (key w : α → ℝ) (xs : List α) {x : ℝ}
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hm : LowerMedian key w xs x) (y : ℝ) :
    loss key w xs x ≤ loss key w xs y := by
  obtain ⟨hl,hu⟩ := hm
  rcases le_total x y with h|h
  · have H := increase_right key w xs h hw
    have e := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*upto key w xs x-mass w xs by linarith)
    linarith
  · have H := increase_left key w xs h hw
    have e := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ mass w xs-2*low key w xs x by linarith)
    linarith

def manhattan (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α) (p : ℝ × ℝ) : ℝ :=
  mass (fun a => w a * (|p.1-(key a).1| + |p.2-(key a).2|)) xs

theorem manhattan_split (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α) (p : ℝ × ℝ) :
    manhattan key w xs p = loss (Prod.fst ∘ key) w xs p.1 + loss (Prod.snd ∘ key) w xs p.2 := by
  unfold manhattan loss
  simp only [mul_add, Function.comp_apply,mass_add]

/-- Part (e). Minimize the two coordinate costs independently. The
resulting point need not be an input record. -/
theorem two_dimensional (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α) (p q : ℝ × ℝ)
    (hw : ∀ a ∈ xs, 0 ≤ w a)
    (hx : LowerMedian (Prod.fst ∘ key) w xs p.1) (hy : LowerMedian (Prod.snd ∘ key) w xs p.2) :
    manhattan key w xs p ≤ manhattan key w xs q := by
  rw [manhattan_split,manhattan_split]
  exact add_le_add (one_dimensional _ _ _ hw hx q.1) (one_dimensional _ _ _ hw hy q.2)

/-- A concrete location algorithm using two weighted selections. -/
noncomputable def location (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α) : Option (ℝ × ℝ) :=
  (sortedMedian (Prod.fst ∘ key) w xs).bind fun a =>
    (sortedMedian (Prod.snd ∘ key) w xs).map fun b => ((key a).1, (key b).2)

theorem location_correct (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hm : 0 < mass w xs) :
    ∃ p, location key w xs = some p ∧ ∀ q, manhattan key w xs p ≤ manhattan key w xs q := by
  obtain ⟨a,_,ha,hx⟩ := sorted_median_correct (Prod.fst ∘ key) w xs hw hm
  obtain ⟨b,_,hb,hy⟩ := sorted_median_correct (Prod.snd ∘ key) w xs hw hm
  refine ⟨((key a).1,(key b).2),by simp [location,ha,hb],fun q => ?_⟩
  exact two_dimensional key w xs _ q hw hx hy

end CLRS.OrderStats.Weighted
