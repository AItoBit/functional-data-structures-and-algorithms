import DisjointSets.AckSequence

namespace CLRS.DisjointSets.Ackermann

open Forest

/-- Two, eight and sixteen singleton elements are first paired into three
trees of ranks 1, 3 and 4. Joining those trees in ascending rank order
produces the counterexample path without compressing its initial node. -/
def witnessUnions : List (Fin 26 × Fin 26) :=
  [(0,1),
   (2,3),(4,5),(6,7),(8,9),(3,5),(7,9),(5,9),
   (10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),
   (11,13),(15,17),(19,21),(23,25),(13,17),(21,25),(17,25),
   (1,9),(9,25)]

def witnessState : Option (State 26) :=
  (runOps (make 26) (witnessUnions.map fun (x,y) => Op.union x y)).map Prod.fst

def witnessRanks : Option (List ℕ × List (Fin 26)) :=
  witnessState.map fun s => ([s.rank 1,s.rank 9,s.rank 25],[s.parent 1,s.parent 9,s.parent 25])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem witnessRanks_spec :
    witnessRanks = some ([1,3,4], [9,25,25]) := by decide

/-- A reachable counterexample for the exact inverse on the number of
created singleton nodes. -/
theorem reachable_decreasing_levels :
    ∃ s, witnessState = some s ∧
      s.parent 1 = 9 ∧ s.parent 9 = 25 ∧
      0 < s.rank 1 ∧ level (alpha 26) (s.rank 9) (s.rank 25) <
        level (alpha 26) (s.rank 1) (s.rank 9) := by
  have inv : alpha 26 = 3 := alpha_small.2.2.2 26 (by decide) (by decide)
  have f := witnessRanks_spec
  unfold witnessRanks at f
  cases h : witnessState with
  | none => simp [h] at f
  | some s =>
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true] at f
    have eq : ([s.rank 1,s.rank 9,s.rank 25],[s.parent 1,s.parent 9,s.parent 25]) =
        ([1,3,4],[9,25,25]) := Option.some.inj f
    have rr := congrArg Prod.fst eq
    have pp := congrArg Prod.snd eq
    change [s.rank 1,s.rank 9,s.rank 25] = [1,3,4] at rr
    change [s.parent 1,s.parent 9,s.parent 25] = [9,25,25] at pp
    have rx := (List.cons.inj rr).1
    have ry := (List.cons.inj (List.cons.inj rr).2).1
    have rz := (List.cons.inj (List.cons.inj (List.cons.inj rr).2).2).1
    have px := (List.cons.inj pp).1
    have py := (List.cons.inj (List.cons.inj pp).2).1
    refine ⟨s,rfl,px,py,by omega,?_⟩
    rw [inv,rx,ry,rz]
    decide

end CLRS.DisjointSets.Ackermann
