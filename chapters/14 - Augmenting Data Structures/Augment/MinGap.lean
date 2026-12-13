import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.WithBot
import Mathlib.Data.List.Sort

namespace CLRS.Augment.MinGap

/-- An empty subtree has no endpoint or pair. A singleton has gap infinity. -/
structure Nonempty where
  lo : ℤ
  hi : ℤ
  gap : WithTop ℤ

abbrev Summary := Option Nonempty

def one (a : ℤ) : Summary := some ⟨a, a, ⊤⟩

def combine : Summary → Summary → Summary
  | none, b => b
  | a, none => a
  | some a, some b => some ⟨a.lo, b.hi, min a.gap (min (↑(b.lo - a.hi) : WithTop ℤ) b.gap)⟩

@[simp] theorem combine_empty_left (s : Summary) : combine none s = s := by cases s <;> rfl
@[simp] theorem combine_empty_right (s : Summary) : combine s none = s := by cases s <;> rfl

theorem combine_assoc (a b c : Summary) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, min_assoc]

def summarize : List ℤ → Summary
  | [] => none
  | a :: xs => combine (one a) (summarize xs)

theorem summarize_append (xs ys : List ℤ) :
    summarize (xs ++ ys) = combine (summarize xs) (summarize ys) := by
  induction xs with
  | nil => simp [summarize]
  | cons a xs ih => simp only [List.cons_append, summarize, ih, combine_assoc]

@[simp] def answer : Summary → WithTop ℤ
  | none => ⊤
  | some s => s.gap

/-- Differences between all ordered pairs of positions. On an increasing
sequence these are precisely the pairwise distances. -/
def differences : List ℤ → List ℤ
  | [] => []
  | a :: xs => xs.map (· - a) ++ differences xs

theorem summarize_cons_lo (a : ℤ) (xs : List ℤ) :
    ∃ s, summarize (a :: xs) = some s ∧ s.lo = a := by
  cases h : summarize xs <;> simp [summarize, one, combine, h]

theorem answer_cons_cons (a b : ℤ) (xs : List ℤ) :
    answer (summarize (a :: b :: xs)) = min (↑(b - a) : WithTop ℤ) (answer (summarize (b :: xs))) := by
  obtain ⟨s, hs, hl⟩ := summarize_cons_lo b xs
  rw [summarize, hs, one, combine]
  simp [hl]

theorem answer_le_every (xs : List ℤ) (hs : xs.Pairwise (· ≤ ·)) :
    ∀ d ∈ differences xs, answer (summarize xs) ≤ (d : WithTop ℤ) := by
  induction xs with
  | nil => simp [differences]
  | cons a xs ih =>
    cases xs with
    | nil => simp [differences]
    | cons b ys =>
      intro d hd
      rw [differences, List.mem_append] at hd
      rw [answer_cons_cons]
      rcases hd with hd | hd
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
        have h : b ≤ v := by
          rcases List.mem_cons.mp hv with rfl | hv
          · rfl
          · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 v hv
        exact (min_le_left _ _).trans (WithTop.coe_le_coe.mpr (by omega))
      · exact (min_le_right _ _).trans (ih (List.pairwise_cons.mp hs).2 d hd)

theorem finite_answer_attained (xs : List ℤ) (d : ℤ)
    (h : answer (summarize xs) = (d : WithTop ℤ)) : d ∈ differences xs := by
  induction xs with
  | nil => simp [summarize] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [summarize, one, combine] at h
    | cons b ys =>
      rw [answer_cons_cons] at h
      by_cases e : (↑(b - a) : WithTop ℤ) ≤ answer (summarize (b :: ys))
      · rw [min_eq_left e] at h
        have hd : b-a = d := WithTop.coe_eq_coe.mp h
        subst d
        exact List.mem_append_left _ (List.mem_map.mpr ⟨b, by simp, rfl⟩)
      · rw [min_eq_right (le_of_not_ge e)] at h
        exact List.mem_append_right _ (ih h)

theorem answer_exact (xs : List ℤ) (hs : xs.Pairwise (· ≤ ·)) :
    (answer (summarize xs) = ⊤ ↔ differences xs = []) ∧
    ∀ d : ℤ, answer (summarize xs) = ↑d ↔
      d ∈ differences xs ∧ ∀ e ∈ differences xs, d ≤ e := by
  have lower := answer_le_every xs hs
  have hit := finite_answer_attained xs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    cases e : differences xs with
    | nil => rfl
    | cons a as =>
      have q := lower a (e ▸ List.mem_cons_self)
      rw [h] at q
      simp at q
  · intro h
    cases ha : answer (summarize xs) with
    | top => rfl
    | coe d => have q := hit d ha; simp [h] at q
  · intro d
    constructor
    · intro h
      exact ⟨hit d h, fun e he => WithTop.coe_le_coe.mp (h ▸ lower e he)⟩
    · intro ⟨hd,hmin⟩
      cases ha : answer (summarize xs) with
      | top => have q := lower d hd; rw [ha] at q; simp at q
      | coe v =>
        have hv : v ∈ differences xs := hit v ha
        have hvd : v ≤ d := by
          have q := lower d hd
          rw [ha] at q
          exact WithTop.coe_le_coe.mp q
        rw [le_antisymm hvd (hmin v hv)]

theorem textbook_example :
    answer (summarize [1,5,9,15,18,22]) = ((3 : ℤ) : WithTop ℤ) := by decide

end CLRS.Augment.MinGap
