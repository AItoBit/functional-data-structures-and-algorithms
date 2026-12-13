import DisjointSets.ForestArray
import DisjointSets.AckSequence

namespace CLRS.DisjointSets.Forest.ArrayState

open Ackermann (Op alpha)

def step (s : ArrayState n) (op : Op n) : Option (ArrayState n × ℕ) :=
  match op with
  | .find x => (s.find x).map fun (t,_,c) => (t,c)
  | .union x y => s.union x y

theorem step_view (s : ArrayState n) (op : Op n) :
    (step s op).map (fun (t,c) => (t.view,c)) = Ackermann.step s.view op := by
  cases op with
  | union x y => exact union_view s x y
  | find x =>
    change ((s.find x).map (fun (t,_,c) => (t,c))).map (fun (t,c) => (t.view,c)) =
      (s.view.find x).map (fun (t,_,c) => (t,c))
    rw [← find_view s x]
    cases s.find x <;> rfl

def runOps (s : ArrayState n) : List (Op n) → Option (ArrayState n × ℕ)
  | [] => some (s,0)
  | op::ops => do
    let (t,c) ← step s op
    let (u,d) ← runOps t ops
    some (u,c+d)

theorem run_view (s : ArrayState n) (ops : List (Op n)) :
    (runOps s ops).map (fun (t,c) => (t.view,c)) = Ackermann.runOps s.view ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h := step_view s op
    cases e : step s op with
    | none => rw [e] at h; simp [runOps,Ackermann.runOps,e,← h,Option.bind]
    | some out =>
      obtain ⟨t,c⟩ := out
      rw [e] at h
      have g := ih t
      cases f : runOps t ops with
      | none => rw [f] at g; simp [runOps,Ackermann.runOps,e,f,← h,← g,Option.bind]
      | some o =>
        obtain ⟨u,d⟩ := o
        rw [f] at g
        simp [runOps,Ackermann.runOps,e,f,← h,← g,Option.bind]

/-- End-to-end inverse-Ackermann bound for the verified indexed implementation.
The measured FIND charge is the number of visited vertices; it determines
the number of parent writes (one fewer). Each link does a constant number
of array operations. -/
theorem inverse_ackermann {n : ℕ} {ops : List (Op n)} {out : ArrayState n} {c : ℕ}
    (h : runOps (make n) ops = some (out,c)) :
    n+c ≤ (n+ops.length)*(3*alpha n+5) := by
  have v := run_view (make n) ops
  rw [h,make_view] at v
  exact Ackermann.disjoint_set_sequence_bound v.symm

end CLRS.DisjointSets.Forest.ArrayState
