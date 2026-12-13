import Amortized.Potential
import Elementary.Adapters

namespace CLRS.Amortized.Stack

inductive Op (α : Type*) where
  | push (x : α)
  | pop
  | multi (k : ℕ)

def step (s : List α) : Op α → List α × ℕ
  | .push x => (x :: s, 1)
  | .pop => (s.drop 1, min 1 s.length)
  | .multi k => (s.drop k, min k s.length)

def pushes : List (Op α) → ℕ
  | [] => 0
  | .push _ :: os => pushes os + 1
  | _ :: os => pushes os

theorem exact_work (s : List α) (ops : List (Op α)) :
    (total step s ops).2 + (total step s ops).1.length = 2 * pushes ops + s.length := by
  induction ops generalizing s with
  | nil => simp [total,pushes]
  | cons o ops ih =>
    have h := ih (step s o).1
    change (step s o).2 + (total step (step s o).1 ops).2 + _ = _
    cases o <;> simp only [total,step,pushes,List.length_cons,List.length_drop] at * <;> omega

theorem push_bound (ops : List (Op α)) : pushes ops ≤ ops.length := by
  induction ops with
  | nil => rfl
  | cons o ops ih => cases o <;> simp [pushes] <;> omega

theorem aggregate (s : List α) (ops : List (Op α)) :
    (total step s ops).2 ≤ 2*ops.length+s.length := by
  have := exact_work s ops
  have := push_bound ops
  omega

theorem stack_charge (s : List α) (o : Op α) :
    charge (fun s : List α => (s.length : ℤ)) step s o ≤ 2 := by
  cases o <;> simp only [charge,step,List.length_cons,List.length_drop] <;> omega

def multiPush (s xs : List α) : List α × ℕ := (xs.reverse ++ s,xs.length)

theorem one_multi_push_arbitrary (xs : List α) :
    (multiPush [] xs).2 = xs.length := rfl

/-- Each backup operation copies at most k objects. One saved unit per
ordinary operation pays for the snapshot after k operations. -/
def backup (k : ℕ) : ℕ → List α → List (Op α) → List α × ℕ
  | _, s, [] => (s,0)
  | j, s, o :: ops =>
    let (t,c) := step s o
    let copy := j+1 = k
    let (u,w) := backup k (if copy then 0 else j+1) t ops
    (u,c + (if copy then t.length else 0) + w)

theorem backup_work (k j : ℕ) (s : List α) (ops : List (Op α))
    (ok : ∀ pre, pre <+: ops → (total step s pre).1.length ≤ k) :
    (backup k j s ops).2 + (backup k j s ops).1.length ≤ 3 * ops.length + s.length + j := by
  induction ops generalizing j s with
  | nil => simp [backup]
  | cons o ops ih =>
    have all : ∀ pre, pre <+: ops → (total step (step s o).1 pre).1.length ≤ k := by
      intro pre preh
      obtain ⟨suffix,hs⟩ := preh
      exact ok (o::pre) ⟨suffix,congrArg (o :: ·) hs⟩
    have one := ok [o] (by exact ⟨ops,rfl⟩)
    change (step s o).1.length ≤ k at one
    have sc := stack_charge s o
    unfold charge at sc
    rw [backup]
    dsimp only
    by_cases h : j+1 = k
    · simp only [if_pos h]
      have h' := ih 0 (step s o).1 all
      simp only [List.length_cons] at *
      omega
    · simp only [if_neg h,Nat.add_zero]
      have h' := ih (j+1) (step s o).1 all
      simp only [List.length_cons] at *
      omega

theorem two_stack_queue [Inhabited α]
    {t : CLRS.Elementary.QueueFromStacks.State α} {n work : ℕ}
    (h : CLRS.Elementary.QueueFromStacks.Run CLRS.Elementary.QueueFromStacks.empty t n work) :
    work ≤ 3*n := CLRS.Elementary.QueueFromStacks.empty_run_bound h

end CLRS.Amortized.Stack
