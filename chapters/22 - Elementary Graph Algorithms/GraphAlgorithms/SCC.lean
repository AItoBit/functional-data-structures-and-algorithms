import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Dedup

namespace CLRS.GraphAlgorithms.SCC

abbrev Digraph (α : Type) := α → α → Bool

/-- A walk may be split at a permitted intermediate vertex. -/
inductive Via (edge : Digraph α) (allowed : List α) : α → α → Prop
  | refl (a : α) : Via edge allowed a a
  | edge : edge a b = true → Via edge allowed a b
  | trans : m ∈ allowed → Via edge allowed a m → Via edge allowed m b → Via edge allowed a b

def Reach (edge : Digraph (Fin n)) := Via edge (List.finRange n)

def Same (edge : Digraph (Fin n)) (a b : Fin n) : Prop :=
  Reach edge a b ∧ Reach edge b a

theorem reach_trans {edge : Digraph (Fin n)} {a b c : Fin n}
    (p : Reach edge a b) (q : Reach edge b c) : Reach edge a c :=
  .trans (List.mem_finRange b) p q

theorem same_refl (edge : Digraph (Fin n)) (a : Fin n) : Same edge a a :=
  ⟨.refl _, .refl _⟩

theorem same_symm {edge : Digraph (Fin n)} {a b : Fin n} :
    Same edge a b → Same edge b a := And.symm

theorem same_trans {edge : Digraph (Fin n)} {a b c : Fin n}
    (p : Same edge a b) (q : Same edge b c) : Same edge a c :=
  ⟨reach_trans p.1 q.1, reach_trans q.2 p.2⟩

theorem Via.mono {edge : Digraph α} {xs ys : List α} {a b : α}
    (p : Via edge xs a b) (incl : ∀ x ∈ xs, x ∈ ys) : Via edge ys a b := by
  induction p with
  | refl a => exact .refl a
  | edge h => exact .edge h
  | trans hm _ _ ih ih' => exact .trans (incl _ hm) ih ih'

def transpose (edge : Digraph α) : Digraph α := fun a b => edge b a

theorem Via.reverse {edge : Digraph α} {xs : List α} {a b : α}
    (p : Via edge xs a b) : Via (transpose edge) xs b a := by
  induction p with
  | refl a => exact .refl a
  | edge h => exact .edge h
  | trans hm _ _ ih ih' => exact .trans hm ih' ih

theorem transpose_reach (edge : Digraph (Fin n)) (a b : Fin n) :
    Reach (transpose edge) a b ↔ Reach edge b a :=
  ⟨Via.reverse, Via.reverse⟩

theorem transpose_components (edge : Digraph (Fin n)) (a b : Fin n) :
    Same (transpose edge) a b ↔ Same edge a b := by
  simp only [Same,transpose_reach, and_comm]

theorem via_nil {edge : Digraph α} {a b : α} :
    Via edge [] a b ↔ a=b ∨ edge a b = true := by
  constructor
  · intro h
    cases h with
    | refl => exact .inl rfl
    | edge h => exact .inr h
    | trans h => simp at h
  · rintro (rfl | h)
    · exact .refl _
    · exact .edge h

/-- The pivot lemma underlying Boolean transitive closure. Repeated
visits to the new pivot can be omitted from a walk. -/
theorem via_cons {edge : Digraph α} {xs : List α} {z a b : α} :
    Via edge (z::xs) a b ↔ Via edge xs a b ∨ (Via edge xs a z ∧ Via edge xs z b) := by
  constructor
  · intro h
    induction h with
    | refl a => exact .inl (.refl a)
    | edge h => exact .inl (.edge h)
    | trans hm _ _ ih ih' =>
      rcases List.mem_cons.mp hm with rfl | old
      · exact .inr ⟨ih.elim id And.left, ih'.elim id And.right⟩
      · rcases ih with p | ⟨p,q⟩ <;> rcases ih' with r | ⟨r,s⟩
        · exact .inl (.trans old p r)
        · exact .inr ⟨.trans old p r,s⟩
        · exact .inr ⟨p,.trans old q r⟩
        · exact .inr ⟨p,s⟩
  · have emb {a b} (r : Via edge xs a b) : Via edge (z::xs) a b :=
      r.mono (by intro x h; exact List.mem_cons_of_mem _ h)
    rintro (p | ⟨p,q⟩)
    · exact emb p
    · exact .trans List.mem_cons_self (emb p) (emb q)

/-- Warshall's Boolean transitive closure, viewed as successive pivot
updates of a matrix. -/
def closed [DecidableEq α] (edge : Digraph α) (pivots : List α) : Digraph α :=
  match pivots with
  | [] => fun a b => decide (a=b) || edge a b
  | k::ks =>
    let prev := closed edge ks
    fun a b => prev a b || (prev a k && prev k b)

theorem closed_correct [DecidableEq α] (edge : Digraph α) (pivots : List α) (a b : α) :
    closed edge pivots a b = true ↔ Via edge pivots a b := by
  induction pivots generalizing a b with
  | nil => simp [closed,via_nil]
  | cons k ks ih =>
    simp [closed,via_cons,ih]

def connected (edge : Digraph (Fin n)) (a b : Fin n) : Bool :=
  let paths := closed edge (List.finRange n)
  paths a b && paths b a

theorem connected_correct (edge : Digraph (Fin n)) (a b : Fin n) :
    connected edge a b = true ↔ Same edge a b := by
  simp [connected, Same, Reach,closed_correct]

def component (edge : Digraph (Fin n)) (a : Fin n) : List (Fin n) :=
  (List.finRange n).filter (connected edge a)

theorem component_exact (edge : Digraph (Fin n)) (a b : Fin n) :
    b ∈ component edge a ↔ Same edge a b := by
  simp [component,connected_correct]

def partition (edge : Digraph (Fin n)) : List (List (Fin n)) :=
  ((List.finRange n).map (component edge)).dedup

theorem partition_covers (edge : Digraph (Fin n)) (a : Fin n) :
    ∃ c ∈ partition edge, a ∈ c := by
  refine ⟨component edge a, ?_, (component_exact edge a a).mpr (same_refl _ _)⟩
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩)

theorem partition_exact (edge : Digraph (Fin n)) (c : List (Fin n)) (hc : c ∈ partition edge)
    (a : Fin n) (ha : a ∈ c) (b : Fin n) :
    b ∈ c ↔ Same edge a b := by
  simp only [partition,List.mem_dedup,List.mem_map] at hc
  obtain ⟨x,_,rfl⟩ := hc
  have xa := (component_exact edge x a).mp ha
  exact (component_exact edge x b).trans
    ⟨fun xb => same_trans (same_symm xa) xb, same_trans xa⟩

/-- Different components cannot have directed walks in both directions. -/
theorem distinct_component_reach {edge : Digraph (Fin n)} {a b a' b' : Fin n}
    (aa : Same edge a a') (bb : Same edge b b') (ab : ¬ Same edge a b)
    (go : Reach edge a b) : ¬ Reach edge b' a' := by
  intro back
  exact ab ⟨go,reach_trans bb.1 (reach_trans back aa.2)⟩

theorem adding_edges_preserves_component {edge edge' : Digraph (Fin n)}
    (incl : ∀ a b, edge a b = true → edge' a b = true) {a b : Fin n}
    (h : Same edge a b) : Same edge' a b := by
  have forward {a b} (r : Reach edge a b) : Reach edge' a b := by
    induction r with
    | refl a => exact .refl a
    | edge h => exact .edge (incl _ _ h)
    | trans hm _ _ p q => exact Via.trans hm p q
  exact ⟨forward h.1,forward h.2⟩

end CLRS.GraphAlgorithms.SCC
