import DynamicProgramming.LayeredPaths
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The maximum-probability labeled walk uses one backward row per symbol.
Loops in the original graph are allowed. The layer index always advances. -/
namespace CLRS.DynamicProgramming.Viterbi

open Layered

structure Edge (n : ℕ) (Symbol R : Type*) where
  target : Fin n
  label : Symbol
  weight : R

abbrev Graph (n : ℕ) (Symbol R : Type*) := Fin n → List (Edge n Symbol R)

abbrev Trace (n : ℕ) (Symbol R : Type*) := List (Fin n × Edge n Symbol R)

variable [Semiring R] [LinearOrder R] [IsOrderedRing R]

def Nonnegative (g : Graph n Symbol R) : Prop :=
  ∀ i e, e ∈ g i → 0 ≤ e.weight

def arc (i : Fin n) (e : Edge n Symbol R) (he : 0 ≤ e.weight) : Arc n R (Fin n × Edge n Symbol R) :=
  ⟨e.target, (i,e), fun a => e.weight * a, fun _ _ hab => mul_le_mul_of_nonneg_left hab he⟩

def layer [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g) (sound : Symbol) :
    Layer n R (Fin n × Edge n Symbol R) :=
  fun i => ((g i).attach.filter fun e => e.val.label == sound).map
    fun e => arc i e.val (h i e.val e.property)

inductive Emits [Semiring R] (g : Graph n Symbol R) :
    Fin n → List Symbol → Trace n Symbol R → R → Prop where
  | empty : Emits g i [] [] 1
  | cons : e ∈ g i → Emits g e.target ss es q → Emits g i (e.label :: ss) ((i,e) :: es) (e.weight * q)

theorem layer_mem [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g) (sound : Symbol)
    (i : Fin n) (a : Arc n R (Fin n × Edge n Symbol R)) :
    a ∈ layer g h sound i ↔
      ∃ (e : Edge n Symbol R) (em : e ∈ g i), e.label = sound ∧ a = arc i e (h i e em) := by
  constructor
  · intro hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    have lab := (List.mem_filter.mp he).2
    exact ⟨e.val,e.property,by simpa using lab,rfl⟩
  · rintro ⟨e,em,lab,rfl⟩
    refine List.mem_map.mpr ⟨⟨e,em⟩, ?_, rfl⟩
    simp [lab]

theorem path_emits [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    (ss : List Symbol) (i : Fin n) (v : R × Trace n Symbol R)
    (p : Path (fun _ => some 1) (ss.map (layer g h)) i v) :
    Emits g i ss v.2 v.1 := by
  induction ss generalizing i v with
  | nil =>
    cases p with
    | stop h => simp at h; subst_vars; exact .empty
  | cons s ss ih =>
    cases p with
    | edge ha hp =>
      obtain ⟨e,he,lab,rfl⟩ := (layer_mem g h s i _).mp ha
      rw [← lab]
      exact .cons he (ih _ _ hp)

theorem emits_path [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    {ss : List Symbol} {i : Fin n} {trace : Trace n Symbol R} {p : R} (e : Emits g i ss trace p) :
    Path (fun _ => some 1) (ss.map (layer g h)) i (p,trace) := by
  induction e with
  | empty => exact .stop rfl
  | @cons i edge ss es q mem _ ih =>
    exact .edge ((layer_mem g h _ _ _).mpr ⟨edge, mem, rfl, rfl⟩) ih

def solve [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    (sounds : List Symbol) (start : Fin n) : Cell R (Fin n × Edge n Symbol R) :=
  (table (fun _ => some 1) (sounds.map (layer g h))).get start

theorem solve_spec [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    (sounds : List Symbol) (start : Fin n) :
    (∀ p trace, solve g h sounds start = some (p,trace) → Emits g start sounds trace p) ∧
    (∀ p trace, Emits g start sounds trace p →
      ∃ q trace', solve g h sounds start = some (q,trace') ∧ p ≤ q) := by
  constructor
  · intro p trace hp
    exact path_emits g h sounds start (p,trace) (table_sound _ _ _ _ hp)
  · intro p trace hp
    obtain ⟨⟨q,trace'⟩,h,qle⟩ := table_complete (emits_path g h hp)
    exact ⟨q,trace',h,qle⟩

theorem solve_none [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    (sounds : List Symbol) (start : Fin n) :
    solve g h sounds start = none ↔ ¬ ∃ trace p, Emits g start sounds trace p := by
  rw [solve, table_none]
  constructor
  · rintro no ⟨trace,p,hp⟩
    exact no ⟨(p,trace), emits_path g h hp⟩
  · rintro no ⟨⟨p,trace⟩,hp⟩
    exact no ⟨trace,p,path_emits g h sounds start _ hp⟩

section Cost
open Finset
open scoped BigOperators

def edgeCount (g : Graph n Symbol R) : ℕ := ∑ i : Fin n, (g i).length

theorem layer_edge_bound [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g) (sound : Symbol) :
    (∑ i : Fin n, (layer g h sound i).length) ≤ edgeCount g := by
  apply Finset.sum_le_sum
  intro i _
  simp only [layer, List.length_map]
  calc
    _ ≤ (g i).attach.length := List.length_filter_le _ _
    _ = _ := by simp

theorem solve_work [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g) (sounds : List Symbol) :
    work (sounds.map (layer g h)) ≤ n + sounds.length * (n + edgeCount g) := by
  simpa only [List.length_map] using work_bound (sounds.map (layer g h)) (edgeCount g)
    (fun a ha => by obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha; exact layer_edge_bound g h s)
/-- Include the label test on every outgoing edge before the filtered
candidate scan counted by the layered table. -/
def solveCharge [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    (sounds : List Symbol) : ℕ :=
  work (sounds.map (layer g h)) + sounds.length * edgeCount g

theorem solveCharge_bound [DecidableEq Symbol] (g : Graph n Symbol R) (h : Nonnegative g)
    (sounds : List Symbol) :
    solveCharge g h sounds ≤ n + sounds.length * (n + 2 * edgeCount g) := by
  unfold solveCharge
  have b := solve_work g h sounds
  rw [two_mul, ← Nat.add_assoc, Nat.mul_add]
  omega
end Cost
end CLRS.DynamicProgramming.Viterbi
