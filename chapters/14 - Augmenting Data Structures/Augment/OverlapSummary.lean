import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.Augment.MaximumOverlap

structure Score (α : Type*) where
  value : ℤ
  atKey : α

structure Nonempty (α : Type*) where
  total : ℤ
  peak : Score α

abbrev Summary (α : Type*) := Option (Nonempty α)

def earlier (a b : Score α) : Score α :=
  if b.value > a.value then b else a

def shift (n : ℤ) (a : Score α) : Score α :=
  ⟨n + a.value, a.atKey⟩

@[simp] theorem shift_add (a b : ℤ) (x : Score α) :
    shift a (shift b x) = shift (a+b) x := by simp [shift, add_assoc]

theorem earlier_assoc (a b c : Score α) :
    earlier (earlier a b) c = earlier a (earlier b c) := by
  unfold earlier
  split_ifs <;> first | rfl | exfalso; omega

theorem shift_earlier (n : ℤ) (a b : Score α) :
    shift n (earlier a b) = earlier (shift n a) (shift n b) := by
  by_cases h : a.value < b.value <;> simp [earlier, shift, h]

theorem earlier_le (a b : Score α) : a.value ≤ (earlier a b).value ∧ b.value ≤ (earlier a b).value := by
  unfold earlier
  split <;> omega

theorem earlier_mem (a b : Score α) : earlier a b = a ∨ earlier a b = b := by
  unfold earlier
  split <;> simp

def combine : Summary α → Summary α → Summary α
  | none, b => b
  | a, none => a
  | some a, some b => some ⟨a.total + b.total, earlier a.peak (shift a.total b.peak)⟩

@[simp] theorem combine_empty_left (s : Summary α) : combine none s = s := by cases s <;> rfl
@[simp] theorem combine_empty_right (s : Summary α) : combine s none = s := by cases s <;> rfl

theorem combine_assoc (a b c : Summary α) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, shift_earlier, earlier_assoc, add_assoc]

def one (weight : α → ℤ) (e : α) : Summary α :=
  some ⟨weight e, ⟨weight e, e⟩⟩

def summarize (weight : α → ℤ) : List α → Summary α
  | [] => none
  | e :: xs => combine (one weight e) (summarize weight xs)

theorem summarize_append (weight : α → ℤ) (xs ys : List α) :
    summarize weight (xs ++ ys) = combine (summarize weight xs) (summarize weight ys) := by
  induction xs with
  | nil => simp [summarize]
  | cons a xs ih => simp only [List.cons_append, summarize, ih, combine_assoc]

/-- Every score is the sum up through the endpoint that carries its witness. -/
def scores (weight : α → ℤ) : List α → List (Score α)
  | [] => []
  | e :: xs => ⟨weight e,e⟩ :: (scores weight xs).map (shift (weight e))

theorem prefix_scores (weight : α → ℤ) (xs : List α) (s : Score α) :
    s ∈ scores weight xs ↔
      ∃ pre e post, xs = pre ++ e :: post ∧ s.atKey = e ∧
        s.value = (pre.map weight).sum + weight e := by
  induction xs generalizing s with
  | nil =>
    constructor
    · simp [scores]
    · rintro ⟨p,e,post,h,_⟩
      cases p <;> simp at h
  | cons a xs ih =>
    constructor
    · intro h
      rw [scores, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨[], a, xs, rfl, rfl, by simp⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        obtain ⟨p,e,post,h,he,hv⟩ := (ih r).mp hr
        exact ⟨a :: p, e, post, by simp [h], he, by simp [shift, hv, add_assoc]⟩
    · rintro ⟨p,e,post,h,he,hv⟩
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [scores, List.mem_cons]
        left
        cases s
        simp_all
      | cons b p =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl,h⟩ := h
        rw [scores, List.mem_cons]
        right
        let r : Score α := ⟨(p.map weight).sum + weight e,e⟩
        refine List.mem_map.mpr ⟨r, (ih r).mpr ⟨p,e,post,h,rfl,rfl⟩, ?_⟩
        cases s
        simp_all [r, shift, add_assoc]

theorem summarize_none (weight : α → ℤ) (xs : List α) :
    summarize weight xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [summarize]
  | cons a xs =>
    cases h : summarize weight xs <;> simp [summarize, one, combine, h]

theorem summarize_sound (weight : α → ℤ) (xs : List α) {s : Nonempty α}
    (h : summarize weight xs = some s) :
    s.total = (xs.map weight).sum ∧ s.peak ∈ scores weight xs ∧
      ∀ p ∈ scores weight xs, p.value ≤ s.peak.value := by
  induction xs generalizing s with
  | nil => simp [summarize] at h
  | cons a xs ih =>
    cases ex : summarize weight xs with
    | none =>
      obtain rfl := (summarize_none weight xs).mp ex
      simp only [summarize, one, combine, Option.some.injEq] at h
      subst s
      simp [scores]
    | some b =>
      obtain ⟨total, mem, upper⟩ := ih ex
      simp only [summarize, ex, one, combine, Option.some.injEq] at h
      subst s
      refine ⟨by simp [total], ?_, ?_⟩
      · rw [scores, List.mem_cons]
        rcases earlier_mem ⟨weight a,a⟩ (shift (weight a) b.peak) with e | e
        · exact Or.inl e
        · apply Or.inr
          change earlier _ _ ∈ _
          rw [e]
          exact List.mem_map.mpr ⟨b.peak,mem,rfl⟩
      · intro p hp
        rw [scores, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact (earlier_le _ _).1
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
          exact (Int.add_le_add_left (upper r hr) (weight a)).trans (earlier_le _ _).2

end CLRS.Augment.MaximumOverlap
