import VEB.Tree
import VEB.Cost

namespace CLRS.VEB.VanEmdeBoas

/-- Count the nontrivial recursive spine in Chapters 20.3's five
recursive operations. A dense/random-access cluster table charges
a fixed number of indexed probes per spine step. -/
inductive Operation
  | member | successor | predecessor | insert | erase
  deriving DecidableEq, Repr

structure Call where
  width : ℕ
  tree : Tree
  key : ℕ

inductive Descent
  | stop
  | summary (tree : Tree) (key : ℕ)
  | cluster (tree : Tree) (key : ℕ)

def descent (op : Operation) (w : ℕ) (t : Tree) (x : ℕ) : Descent :=
  match t with
  | .empty => .stop
  | .node a b s ts =>
    let h := high w x
    let l := low w x
    let c := cluster ts h
    match op with
    | .member =>
      if x = a ∨ x = b then .stop else .cluster c l
    | .successor =>
      if x < a then .stop else
        if ((maximum c).map fun m => decide (l < m)).getD false then .cluster c l
        else .summary s h
    | .predecessor =>
      if b < x then .stop else
        if ((minimum c).map fun m => decide (m < l)).getD false then .cluster c l
        else .summary s h
    | .insert =>
      let y := max a x
      let i := high w y
      let j := low w y
      let c' := cluster ts i
      if (minimum c').isNone then .summary s i else .cluster c' j
    | .erase =>
      if a = b then .stop else
        let promote := if x = a then (minimum s).bind fun i =>
          (minimum (cluster ts i)).map (index w i) else some x
        match promote with
        | none => .stop
        | some y =>
          let i := high w y
          let j := low w y
          let c' := cluster ts i
          if minimum c' = maximum c' then .summary s i else .cluster c' j

def spineWork (op : Operation) (w : ℕ) (t : Tree) (x : ℕ) : ℕ :=
  if _hw : 1 < w then
    match descent op w t x with
    | .stop => 1
    | .summary next y => spineWork op (highWidth w) next y + 1
    | .cluster next y => spineWork op (lowWidth w) next y + 1
  else 1
termination_by w
decreasing_by all_goals first | exact highWidth_lt _hw | exact lowWidth_lt _hw

theorem spine_trace (op : Operation) (w : ℕ) (t : Tree) (x : ℕ) :
    Cost.Trace w (spineWork op w t x) := by
  rw [spineWork]
  by_cases hw : 1 < w
  · rw [dif_pos hw]
    cases descent op w t x with
    | stop => exact .immediate _
    | summary n y =>
      exact .recur _ _ _ hw (by unfold highWidth Cost.upper; omega)
        (spine_trace op (highWidth w) n y)
    | cluster n y =>
      exact .recur _ _ _ hw (by unfold lowWidth Cost.upper; omega)
        (spine_trace op (lowWidth w) n y)
  · rw [dif_neg hw]
    exact .immediate _
termination_by w
decreasing_by all_goals first | exact highWidth_lt hw | exact lowWidth_lt hw

/-- Exact model counts one charged unit per level, excluding the cost of
the persistent association list used by the executable reference tree. -/
theorem spine_log (op : Operation) (w : ℕ) (t : Tree) (x : ℕ) :
    spineWork op w t x ≤ Nat.clog 2 (Nat.log 2 (2 ^ w)) + 1 :=
  Cost.trace_universe (spine_trace op w t x)

end CLRS.VEB.VanEmdeBoas
