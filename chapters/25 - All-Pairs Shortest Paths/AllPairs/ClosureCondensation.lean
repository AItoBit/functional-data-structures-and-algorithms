import AllPairs.Closure
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.AllPairs.Closure

/-- A component projection whose fibers are strongly connected, retaining
precisely the original edges between distinct fibers. -/
structure Condenses (g : Relation α) (h : Relation β) (component : α → β) : Prop where
  onto : Function.Surjective component
  fiber : ∀ a b, component a = component b → Reach g a b
  projects : ∀ a b, g a b = true → component a = component b ∨ h (component a) (component b) = true
  lifts : ∀ i j, h i j = true →
    ∃ a b, component a = i ∧ component b = j ∧ g a b = true

theorem Condenses.project {g : Relation α} {h : Relation β} {component : α → β}
    (c : Condenses g h component) {a b : α} (p : Reach g a b) :
    Reach h (component a) (component b) := by
  induction p with
  | refl => exact .refl _
  | arc e =>
    rcases c.projects _ _ e with eq | r
    · rw [eq]; exact .refl _
    · exact .arc r
  | trans _ _ l r => exact .trans l r

theorem Condenses.lift {g : Relation α} {h : Relation β} {component : α → β}
    (c : Condenses g h component) {i j : β} (p : Reach h i j) :
    ∀ a b, component a = i → component b = j → Reach g a b := by
  induction p with
  | refl =>
    intro a b ha hb
    exact c.fiber a b (ha.trans hb.symm)
  | arc e =>
    intro a b ha hb
    obtain ⟨x,y,hx,hy,arc⟩ := c.lifts _ _ e
    exact .trans (c.fiber a x (ha.trans hx.symm))
      (.trans (.arc arc) (c.fiber y b (hy.trans hb.symm)))
  | @trans i k j _ _ l r =>
    intro a b ha hb
    obtain ⟨x,hx⟩ := c.onto k
    exact .trans (l a x ha hx) (r x b hx hb)

theorem Condenses.reach_iff {g : Relation α} {h : Relation β} {component : α → β}
    (c : Condenses g h component) (a b : α) :
    Reach g a b ↔ Reach h (component a) (component b) :=
  ⟨c.project,fun p => c.lift p a b rfl rfl⟩

/-- Expand only reachable component pairs. Reflexive quotient pairs
expand to all ordered pairs inside a single component. -/
def expand (fiber : β → List α) (closure : List (β × β)) : List (α × α) :=
  closure.flatMap fun (c,d) => (fiber c).flatMap fun a => (fiber d).map fun b => (a,b)

theorem expand_spec {g : Relation α} {h : Relation β} {component : α → β}
    (c : Condenses g h component) (fiber : β → List α)
    (fiber_ok : ∀ a b, a ∈ fiber b ↔ component a = b)
    (closure : List (β × β))
    (ok : ∀ a b, (a,b) ∈ closure ↔ Reach h a b) (a b : α) :
    (a,b) ∈ expand fiber closure ↔ Reach g a b := by
  constructor
  · intro hm
    simp only [expand,List.mem_flatMap,List.mem_map] at hm
    obtain ⟨⟨i,j⟩,mem,x,hx,y,hy,eq⟩ := hm
    cases eq
    exact c.lift ((ok i j).mp mem) _ _ ((fiber_ok a i).mp hx) ((fiber_ok b j).mp hy)
  · intro hm
    simp only [expand,List.mem_flatMap,List.mem_map]
    exact ⟨(component a,component b),(ok _ _).mpr (c.project hm),
      a,(fiber_ok _ _).mpr rfl,b,(fiber_ok _ _).mpr rfl,rfl⟩

/-- Output-size accounting for the Cartesian-product expansion. Each
quotient pair contributes one visit per expanded original pair. -/
theorem expand_length (fiber : β → List α) (closure : List (β × β)) :
    (expand fiber closure).length =
      (closure.map fun (c,d) => (fiber c).length * (fiber d).length).sum := by
  have count (as bs : List α) : (as.flatMap fun a => bs.map fun b => (a,b)).length =
      as.length * bs.length := by
    induction as with
    | nil => simp
    | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  unfold expand
  induction closure with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp [count,ih]

end CLRS.AllPairs.Closure
