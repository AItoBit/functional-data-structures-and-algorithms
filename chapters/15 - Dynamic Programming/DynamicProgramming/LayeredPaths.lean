import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Monotone.Basic
import Init.Data.Vector
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Basic

/-! A table for paths through a prescribed sequence of layers.
Each column represents a state. The cell stores a score and the shared
suffix of a witnessing path. -/
namespace CLRS.DynamicProgramming.Layered

def choose [LinearOrder R] {W : Type*} :
    Option (R × W) → Option (R × W) → Option (R × W)
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.1 ≤ b.1 then some b else some a

def best [LinearOrder R] {W : Type*} : List (Option (R × W)) → Option (R × W)
  | [] => none
  | a :: as => choose a (best as)

theorem choose_source [LinearOrder R] {a b : Option (R × W)} {c : R × W}
    (h : choose a b = some c) : a = some c ∨ b = some c := by
  cases a <;> cases b <;> simp [choose] at h ⊢ <;> try exact h
  split at h <;> first | exact Or.inl (Option.some.inj h) | exact Or.inr (Option.some.inj h)

theorem choose_left [LinearOrder R] (a : R × W) (b : Option (R × W)) :
    ∃ c, choose (some a) b = some c ∧ a.1 ≤ c.1 := by
  cases b with
  | none => exact ⟨a, rfl, le_rfl⟩
  | some b =>
    by_cases h : a.1 ≤ b.1
    · exact ⟨b, if_pos h, h⟩
    · exact ⟨a, if_neg h, le_rfl⟩

theorem choose_right [LinearOrder R] (a : Option (R × W)) (b : R × W) :
    ∃ c, choose a (some b) = some c ∧ b.1 ≤ c.1 := by
  cases a with
  | none => exact ⟨b, rfl, le_rfl⟩
  | some a =>
    by_cases h : a.1 ≤ b.1
    · exact ⟨b, if_pos h, le_rfl⟩
    · exact ⟨a, if_neg h, le_of_not_ge h⟩

theorem best_source [LinearOrder R] {xs : List (Option (R × W))} {c : R × W}
    (h : best xs = some c) : some c ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rcases choose_source h with h | h
    · exact List.mem_cons.mpr (Or.inl h.symm)
    · exact List.mem_cons_of_mem _ (ih h)

theorem best_upper [LinearOrder R] {xs : List (Option (R × W))} {a : R × W}
    (h : some a ∈ xs) : ∃ c, best xs = some c ∧ a.1 ≤ c.1 := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst b
      exact choose_left a (best bs)
    · obtain ⟨d,hd,le⟩ := ih h
      rw [best, hd]
      obtain ⟨c,hc,le'⟩ := choose_right b d
      exact ⟨c,hc,le.trans le'⟩

structure Arc (n : ℕ) (R W : Type*) [LE R] where
  target : Fin n
  token : W
  extend : R → R
  mono : ∀ a b, a ≤ b → extend a ≤ extend b

abbrev Layer (n : ℕ) (R W : Type*) [LE R] := Fin n → List (Arc n R W)

abbrev Cell (R W : Type*) := Option (R × List W)

@[simp] theorem vector_get (f : Fin n → A) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  exact Vector.getElem_ofFn i.isLt

abbrev Row (n : ℕ) (R W : Type*) := Vector (Cell R W) n

def prepend [LE R] (a : Arc n R W) (v : R × List W) : R × List W :=
  (a.extend v.1, a.token :: v.2)

def next [LinearOrder R] (g : Layer n R W) (r : Row n R W) : Row n R W :=
  Vector.ofFn fun i => best ((g i).map fun a => (r.get a.target).map (prepend a))

def table [LinearOrder R] (finish : Fin n → Option R) : List (Layer n R W) → Row n R W
  | [] => Vector.ofFn fun i => (finish i).map fun z => (z, [])
  | g :: gs => next g (table finish gs)

inductive Path [LE R] (finish : Fin n → Option R) :
    List (Layer n R W) → Fin n → R × List W → Prop where
  | stop : finish i = some z → Path finish [] i (z, [])
  | edge : a ∈ g i → Path finish gs a.target v →
      Path finish (g :: gs) i (prepend a v)

theorem table_sound [LinearOrder R] (finish : Fin n → Option R) (gs : List (Layer n R W))
    (i : Fin n) (v : R × List W) (h : (table finish gs).get i = some v) :
    Path finish gs i v := by
  induction gs generalizing i v with
  | nil =>
    simp only [table, vector_get] at h
    cases hz : finish i with
    | none => simp [hz] at h
    | some z =>
      rw [hz] at h
      cases h
      exact .stop hz
  | cons g gs ih =>
    simp only [table, next, vector_get] at h
    obtain ⟨a,ha,hm⟩ := List.mem_map.mp (best_source h)
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some.mp hm
    exact .edge ha (ih _ _ hu)

theorem table_complete [LinearOrder R] {finish : Fin n → Option R} {gs : List (Layer n R W)}
    {i : Fin n} {v : R × List W} (h : Path finish gs i v) :
    ∃ u, (table finish gs).get i = some u ∧ v.1 ≤ u.1 := by
  induction h with
  | stop h => simp [table, h]
  | @edge g a gs v i ha hp ih =>
    obtain ⟨b,hb,le⟩ := ih
    simp only [table, next, vector_get]
    have hm : some (prepend a b) ∈ (g i).map
        (fun a => ((table finish gs).get a.target).map (prepend a)) :=
      List.mem_map.mpr ⟨a,ha,by simp [hb]⟩
    obtain ⟨c,hc,le'⟩ := best_upper hm
    exact ⟨c,hc,(a.mono _ _ le).trans le'⟩

theorem table_none [LinearOrder R] (finish : Fin n → Option R) (gs : List (Layer n R W))
    (i : Fin n) : (table finish gs).get i = none ↔ ¬ ∃ v, Path finish gs i v := by
  constructor
  · intro hn h
    obtain ⟨v,hv⟩ := h
    obtain ⟨u,hu,_⟩ := table_complete hv
    rw [hn] at hu
    contradiction
  · intro no
    cases h : (table finish gs).get i with
    | none => rfl
    | some v => exact (no ⟨v,table_sound finish gs i v h⟩).elim

section Cost
open Finset
open scoped BigOperators

/-- Count candidate extensions and comparisons. A layer looks up the
previous row once per outgoing arc. Each witness extension is one cons. -/
def layerWork [LE R] (g : Layer n R W) : ℕ := n + ∑ i : Fin n, (g i).length

def work [LE R] : List (Layer n R W) → ℕ
  | [] => n
  | g :: gs => layerWork g + work gs

theorem work_bound [LE R] (gs : List (Layer n R W)) (D : ℕ)
    (h : ∀ g ∈ gs, ∑ i : Fin n, (g i).length ≤ D) :
    work gs ≤ n + gs.length * (n + D) := by
  induction gs with
  | nil => simp [work]
  | cons g gs ih =>
    have e := h g List.mem_cons_self
    have q := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [work, layerWork, List.length_cons, Nat.add_mul, one_mul]
    omega
end Cost
end CLRS.DynamicProgramming.Layered
