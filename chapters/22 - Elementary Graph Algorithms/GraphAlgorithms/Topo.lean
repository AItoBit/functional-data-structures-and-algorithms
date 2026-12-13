import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic

namespace CLRS.GraphAlgorithms.Topo

/-- All edges between vertices in the output must point forward. In
particular, a vertex with a self-loop cannot occur in the output. -/
def Ordered (edge : α → α → Bool) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => edge b a = false) ∧ ∀ x ∈ xs, edge x x = false

def Source [DecidableEq α] (edge : α → α → Bool) (xs : List α) (x : α) : Prop :=
  x ∈ xs ∧ ∀ y ∈ xs, edge y x = false

def source? (edge : α → α → Bool) (xs : List α) : Option α :=
  xs.find? fun x => xs.all fun y => !(edge y x)

theorem source_some [DecidableEq α] {edge : α → α → Bool} {xs : List α} {x : α}
    (h : source? edge xs = some x) : Source edge xs x := by
  have hh : xs.find? (fun x => xs.all fun y => !(edge y x)) = some x := h
  refine ⟨List.mem_of_find?_eq_some hh, ?_⟩
  intro y hy
  have all : xs.all (fun z => !(edge z x)) = true := List.find?_some (p := fun v => xs.all fun y => !(edge y v)) (a := x) hh
  have q := (List.all_eq_true.mp all) y hy
  simpa using q

/-- The scan-based version of source elimination. At a successful step,
delete one source and all of its outgoing edges by restricting to the
remaining vertices. -/
def peel [DecidableEq α] (edge : α → α → Bool) : ℕ → List α → Option (List α)
  | 0, xs => if xs.isEmpty then some [] else none
  | _+1, [] => some []
  | fuel+1, x::xs => (source? edge (x::xs)).bind fun y =>
      (peel edge fuel ((x::xs).erase y)).map (y :: ·)

def sort [DecidableEq α] (edge : α → α → Bool) (xs : List α) : Option (List α) :=
  peel edge xs.length xs

theorem source_exists [DecidableEq α] {e : α → α → Bool} {xs : List α} {x : α}
    (h : Source e xs x) : ∃ y, source? e xs = some y := by
  cases hs : source? e xs with
  | none =>
    have hh := List.find?_eq_none.mp (show xs.find? _ = none from hs) x h.1
    exact (hh (List.all_eq_true.mpr (fun y hy => by simpa using h.2 y hy))).elim
  | some y => exact ⟨y,rfl⟩

theorem ordered_cons_source [DecidableEq α] {e : α → α → Bool} {xs : List α} {x : α}
    (h : Ordered e (x::xs)) : Source e (x::xs) x := by
  refine ⟨by simp, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h.2 y hy
  · exact (List.pairwise_cons.mp h.1).1 _ hy

theorem ordered_sublist {e : α → α → Bool} {xs ys : List α}
    (sub : xs.Sublist ys) (h : Ordered e ys) : Ordered e xs :=
  ⟨List.Pairwise.sublist sub h.1, fun x hx => h.2 x (sub.subset hx)⟩

theorem peel_sound [DecidableEq α] (e : α → α → Bool)
    (fuel : ℕ) {xs ys : List α} (eq : peel e fuel xs = some ys) :
    ys.Perm xs ∧ Ordered e ys := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil =>
      have : ys = [] := by simpa [peel] using eq.symm
      subst ys
      exact ⟨.nil, by simp [Ordered]⟩
    | cons x xs => simp [peel] at eq
  | succ fuel ih =>
    cases xs with
    | nil =>
      have : ys = [] := by simpa [peel] using eq.symm
      subst ys
      exact ⟨.nil, by simp [Ordered]⟩
    | cons x xs =>
      cases h : source? e (x::xs) with
      | none => simp [peel,h] at eq
      | some v =>
        cases rec : peel e fuel ((x::xs).erase v) with
        | none => simp [peel,h,rec] at eq
        | some zs =>
          have ee : v::zs = ys := by simpa [peel,h,rec] using eq
          subst ys
          obtain ⟨p,ord⟩ := ih rec
          have src := source_some h
          refine ⟨(p.cons v).trans (List.perm_cons_erase src.1).symm, ?_⟩
          refine ⟨List.pairwise_cons.mpr ⟨fun y hy => src.2 y (List.erase_subset (p.mem_iff.mp hy)), ord.1⟩, ?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact src.2 z src.1
          · exact ord.2 z hz

theorem peel_complete [DecidableEq α] (e : α → α → Bool) (fuel : ℕ)
    {xs ys : List α} (hf : xs.length ≤ fuel) (p : ys.Perm xs) (ord : Ordered e ys) :
    ∃ zs, peel e fuel xs = some zs := by
  induction fuel generalizing xs ys with
  | zero =>
    have emp : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst xs
    exact ⟨[], rfl⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs =>
      cases ys with
      | nil => simp at p
      | cons y ys =>
        have s : Source e (x::xs) y := by
          have old := ordered_cons_source ord
          exact ⟨p.mem_iff.mp old.1, fun a ha => old.2 a (p.mem_iff.mpr ha)⟩
        obtain ⟨z,hz⟩ := source_exists s
        have nz := source_some hz
        have len := (List.perm_cons_erase nz.1).length_eq
        obtain ⟨zs,run⟩ := ih (by simp only [List.length_cons] at len hf; omega)
          (p.erase z) (ordered_sublist List.erase_sublist ord)
        exact ⟨z::zs, by simp [peel,hz,run]⟩

theorem sort_correct [DecidableEq α] {e : α → α → Bool} {xs ys : List α}
    (h : sort e xs = some ys) : ys.Perm xs ∧ Ordered e ys :=
  peel_sound _ _ h

theorem sort_fails_iff [DecidableEq α] (e : α → α → Bool) (xs : List α) :
    sort e xs = none ↔ ¬ ∃ ys, ys.Perm xs ∧ Ordered e ys := by
  constructor
  · rintro h ⟨ys,p,ord⟩
    obtain ⟨zs,hz⟩ := peel_complete e xs.length (Nat.le_refl _) p ord
    rw [sort,hz] at h
    contradiction
  · intro h
    cases t : sort e xs with
    | none => rfl
    | some ys => exact (h ⟨ys,sort_correct t⟩).elim

end CLRS.GraphAlgorithms.Topo
