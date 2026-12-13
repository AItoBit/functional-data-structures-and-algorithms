import Mathlib.Data.List.Nodup

/-! # Destructive union of disjoint linked lists

A heap header stores its head and tail. A memory is an address-to-successor
map. Updating a slot models one RAM pointer write.
-/
namespace CLRS.Elementary.ListSplice

variable {α : Type*} [DecidableEq α]

structure Header (α : Type*) where
  head : Option α
  tail : Option α

def header (xs : List α) : Header α := ⟨xs.head?, xs.getLast?⟩

def links (next : α → Option α) : List α → Option α → Prop
  | [], _ => True
  | x :: xs, stop => next x = (xs.head?).or stop ∧ links next xs stop

def linkWrite (next : α → Option α) (tail : α) (head : Option α) (a : α) :=
  if a = tail then head else next a

/-- Only one link can change. Reading or modifying the input chains is unnecessary. -/
def splice (next : α → Option α) (l r : Header α) :
    Header α × (α → Option α) × ℕ :=
  match l.tail, r.head with
  | some tail, some head => (⟨l.head, r.tail⟩, linkWrite next tail (some head), 1)
  | none, _ => (r, next, 0)
  | _, none => (l, next, 0)

omit [DecidableEq α] in
theorem links_congr {f g : α → Option α} (xs : List α) (stop : Option α)
    (h : ∀ a ∈ xs, f a = g a) : links f xs stop ↔ links g xs stop := by
  induction xs with
  | nil => simp [links]
  | cons x xs ih =>
    simp only [links, h x (by simp)]
    rw [ih (fun a ha => h a (by simp [ha]))]

omit [DecidableEq α] in
theorem links_append {next : α → Option α} (xs ys : List α) (h : links next xs ys.head?)
    (h' : links next ys none) : links next (xs ++ ys) none := by
  induction xs with
  | nil => exact h'
  | cons x xs ih =>
    refine ⟨?_, ih h.2⟩
    cases xs <;> simpa [links] using h.1

theorem links_patch_last (next : α → Option α) (xs : List α) (tail : α) (stop : Option α)
    (ht : xs.getLast? = some tail) (hn : xs.Nodup) (h : links next xs none) :
    links (linkWrite next tail stop) xs stop := by
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst tail
      simp [links, linkWrite]
    | cons y ys =>
      have hm : tail ∈ y :: ys := List.mem_of_getLast? (by simpa using ht)
      have hxt : x ≠ tail := fun he => (List.nodup_cons.mp hn).1 (he ▸ hm)
      exact ⟨by simpa [links, linkWrite, hxt] using h.1, ih (by simpa using ht) hn.tail h.2⟩

theorem splice_correct (next : α → Option α) (xs ys : List α)
    (hx : links next xs none) (hy : links next ys none)
    (hn : xs.Nodup) (hd : List.Disjoint xs ys) :
    (splice next (header xs) (header ys)).1 = header (xs ++ ys) ∧
      links (splice next (header xs) (header ys)).2.1 (xs ++ ys) none ∧
      (splice next (header xs) (header ys)).2.2 ≤ 1 := by
  cases xs with
  | nil => simpa [header, splice]
  | cons x xs =>
    cases ys with
    | nil => simp [header, splice, List.getLast?_eq_getLast]
             exact hx
    | cons y ys =>
      let tail := (x :: xs).getLast (by simp)
      have ht : (x :: xs).getLast? = some tail := List.getLast?_eq_getLast _
      have hm : tail ∈ x :: xs := List.mem_of_getLast? ht
      have hy' : links (linkWrite next tail (some y)) (y :: ys) none := by
        apply (links_congr _ _ _).mp hy
        intro a ha
        have hne : a ≠ tail := fun he => hd hm (he ▸ ha)
        simp [linkWrite, hne]
      have hx' : links (linkWrite next tail (some y)) (x :: xs) (some y) :=
        links_patch_last next _ tail _ ht hn hx
      simp only [header, List.head?_cons, ht, splice, List.cons_append, true_and, Nat.le_refl,
        and_true]
      exact ⟨by rw [← List.cons_append, List.getLast?_append, List.getLast?_eq_getLast (by simp : (y :: ys) ≠ [])]; rfl, links_append _ (y :: ys) hx' hy'⟩

omit [DecidableEq α] in
theorem union_members (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : List.Disjoint xs ys) :
    (xs ++ ys).Nodup ∧ ∀ x, x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys :=
  ⟨List.nodup_append.mpr ⟨hx, hy, hd⟩, fun _ => List.mem_append⟩

end CLRS.Elementary.ListSplice
