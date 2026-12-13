import DisjointSets.AckLog
import DisjointSets.ForestArray

namespace CLRS.DisjointSets.Ackermann

open Forest

def arrayStep (s : ArrayState n) (op : Op n) : Option (ArrayState n × ℕ) :=
  match op with
  | .find x => (s.find x).map fun (t,_,c) => (t,c)
  | .union x y => s.union x y

theorem arrayStep_view (s : ArrayState n) (op : Op n) :
    (arrayStep s op).map (fun (t,c) => (t.view,c)) = step s.view op := by
  cases op with
  | union x y => exact s.union_view x y
  | find x =>
    have v := s.find_view x
    simp only [arrayStep,step]
    rw [← v]
    simp [Option.map_map,Function.comp_def]

def runArray (s : ArrayState n) : List (Op n) → Option (ArrayState n × ℕ)
  | [] => some (s,0)
  | o::os => do
    let (t,c) ← arrayStep s o
    let (u,d) ← runArray t os
    some (u,c+d)

theorem runArray_view (s : ArrayState n) (ops : List (Op n)) :
    (runArray s ops).map (fun (t,c) => (t.view,c)) = runOps s.view ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have stepRef := arrayStep_view s op
    cases e : arrayStep s op with
    | none =>
      simp only [e,Option.map_none] at stepRef
      simp [runArray,runOps,e,← stepRef,Option.bind]
    | some out =>
      obtain ⟨t,c⟩ := out
      simp only [e,Option.map_some] at stepRef
      have tail := ih t
      cases g : runArray t ops with
      | none =>
        simp only [g,Option.map_none] at tail
        simp [runArray,runOps,e,← stepRef, g, ← tail, Option.bind]
      | some o =>
        obtain ⟨u,d⟩ := o
        simp only [g,Option.map_some] at tail
        simp [runArray,runOps,e,← stepRef,g,← tail,Option.bind]

/-- The two inverse-Ackermann bounds also apply to the indexed-array
implementation, by a refinement preserving the counted operation cost.
Costs are measured in units of abstract array access and update. -/
theorem array_sequence_total (n : ℕ) (ops : List (Op n)) :
    ∃ t c, runArray (ArrayState.make n) ops = some (t,c) ∧
      n+c ≤ (n+ops.length)*(3*alpha n+5) ∧
      n+c ≤ (n+ops.length)*(3*alphaLog n+5) := by
  obtain ⟨t,c,e,b,lb⟩ := disjoint_set_sequence_total n ops
  have ref := runArray_view (ArrayState.make n) ops
  rw [ArrayState.make_view,e] at ref
  cases eq : runArray (ArrayState.make n) ops with
  | none => simp [eq] at ref
  | some out =>
    obtain ⟨u,d⟩ := out
    simp [eq] at ref
    obtain ⟨_,rfl⟩ := ref
    exact ⟨u,d,rfl,b,lb⟩

end CLRS.DisjointSets.Ackermann
