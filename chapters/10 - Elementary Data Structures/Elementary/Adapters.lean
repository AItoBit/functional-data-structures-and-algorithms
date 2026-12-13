import Elementary.Stack

namespace CLRS.Elementary

namespace QueueFromStacks

structure State (α : Type*) where
  incoming : List α
  outgoing : List α

def empty : State α := ⟨[], []⟩

def contents (s : State α) := s.outgoing ++ s.incoming.reverse

def enqueue (s : State α) (x : α) : State α := { s with incoming := x :: s.incoming }

def dequeue (s : State α) : Access (α × State α) × ℕ :=
  match s.outgoing with
  | x :: xs => (.ok (x, ⟨s.incoming, xs⟩), 1)
  | [] => match s.incoming.reverse with
    | [] => (.underflow, 0)
    | x :: xs => (.ok (x, ⟨[], xs⟩), 2 * s.incoming.length + 1)

theorem enqueue_spec (s : State α) (x : α) :
    contents (enqueue s x) = contents s ++ [x] := by simp [contents, enqueue, List.append_assoc]

theorem dequeue_spec (s : State α) (x : α) (xs : List α) (h : contents s = x :: xs) :
    ∃ t, (dequeue s).1 = .ok (x,t) ∧ contents t = xs := by
  obtain ⟨incoming, outgoing⟩ := s
  cases outgoing with
  | nil =>
    simp [contents] at h
    refine ⟨⟨[], xs⟩, ?_, by simp [contents]⟩
    simp [dequeue, h]
  | cons y ys =>
    simp [contents] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨⟨incoming, ys⟩, rfl, ?_⟩
    exact h

theorem dequeue_empty (s : State α) (h : contents s = []) : dequeue s = (.underflow, 0) := by
  obtain ⟨incoming, outgoing⟩ := s
  simp [contents] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem transfer_cost (ins : List α) (h : ins ≠ []) :
    (dequeue (⟨ins, []⟩ : State α)).2 = 2 * ins.length + 1 := by
  cases eq : ins.reverse with
  | nil => exact (h (by simpa using eq)).elim
  | cons x xs => simp [dequeue, eq]

theorem dequeue_work_bound (s : State α) :
    (dequeue s).2 ≤ 2 * (contents s).length + 1 := by
  obtain ⟨ins, outs⟩ := s
  cases outs with
  | nil =>
    cases eq : ins.reverse with
    | nil => simp [dequeue, eq]
    | cons x xs =>
      have len := congrArg List.length eq
      simp only [List.length_reverse, List.length_cons] at len
      simp [dequeue, contents, eq, len]
  | cons x xs => simp [dequeue]

/-- Two units of potential fund the future pop and push for each transferred element. -/
def potential (s : State α) := 2 * s.incoming.length

theorem enqueue_amortized (s : State α) (x : α) :
    1 + potential (enqueue s x) = 3 + potential s := by
  simp [potential, enqueue]; omega

theorem dequeue_amortized (s t : State α) (x : α) (c : ℕ)
    (h : dequeue s = (.ok (x, t), c)) : c + potential t = 1 + potential s := by
  obtain ⟨ins, outs⟩ := s
  cases outs with
  | nil =>
    generalize hy : ins.reverse = ys
    cases ys with
    | nil => simp [dequeue, hy] at h
    | cons y ys =>
      simp [dequeue, hy] at h
      obtain ⟨⟨_, rfl⟩, rfl⟩ := h
      simp [potential, Nat.add_comm]
  | cons y ys =>
    simp [dequeue] at h
    obtain ⟨⟨_, rfl⟩, rfl⟩ := h
    rfl

inductive Step : State α → State α → ℕ → Prop where
  | enqueue (s : State α) (x : α) : Step s (enqueue s x) 1
  | dequeue {s t : State α} {x : α} {c : ℕ} (h : dequeue s = (.ok (x,t), c)) : Step s t c
  | underflow {s : State α} (h : dequeue s = (.underflow, 0)) : Step s s 0

inductive Run : State α → State α → ℕ → ℕ → Prop where
  | nil (s : State α) : Run s s 0 0
  | cons {s t u : State α} {c count work : ℕ} :
      Step s t c → Run t u count work → Run s u (count+1) (c+work)

theorem step_bound {s t : State α} {c : ℕ} (h : Step s t c) :
    c + potential t ≤ 3 + potential s := by
  cases h with
  | enqueue x => rw [enqueue_amortized]
  | dequeue h => have := dequeue_amortized _ _ _ _ h; omega
  | underflow _ => omega

theorem work_bound {s t : State α} {count work : ℕ} (run : Run s t count work) :
    work + potential t ≤ 3 * count + potential s := by
  induction run with
  | nil => simp
  | cons step _ ih => have := step_bound step; omega

theorem empty_run_bound {t : State α} {count work : ℕ} (run : Run empty t count work) :
    work ≤ 3 * count := by
  have := work_bound run
  simp [potential, empty] at this
  omega

end QueueFromStacks

namespace StackFromQueues

/-- The state stores the active FIFO queue. The spare queue starts empty at each pop,
    receives all but the last item, and becomes the new active queue. -/
abbrev State (α : Type*) := List α

def push (q : State α) (x : α) : State α := q ++ [x]

def contents (q : State α) : List α := q.reverse

theorem push_spec (q : State α) (x : α) : contents (push q x) = x :: contents q := by
  simp [contents, push]

/-- The spare queue is accumulated in reverse order, with one constant-size
    rear insertion per move. The final reversal exposes its front-to-back view. -/
def popLoop (spareRev : List α) (work : ℕ) : List α → Access (α × List α) × ℕ
  | [] => (.underflow, work)
  | [x] => (.ok (x, spareRev.reverse), work + 1)
  | x :: y :: xs => popLoop (x :: spareRev) (work + 2) (y :: xs)

theorem popLoop_spec (q : List α) (h : q ≠ []) (r : List α) (work : ℕ) :
    ∃ x spare, popLoop r work q = (.ok (x, r.reverse ++ spare), work + (2*q.length-1)) ∧
      q = spare ++ [x] := by
  induction q generalizing r work with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, [], by simp [popLoop], rfl⟩
    | cons z zs =>
      obtain ⟨x, spare, he, hs⟩ := ih (by simp) (y :: r) (work + 2)
      refine ⟨x, y :: spare, ?_, congrArg (y :: ·) hs⟩
      simp only [popLoop, he, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.length_cons, Prod.mk.injEq, true_and]
      omega

def pop (q : State α) := popLoop [] 0 q

theorem pop_correct (q : State α) (h : q ≠ []) :
    ∃ x spare, pop q = (.ok (x, spare), 2*q.length-1) ∧
      contents q = x :: contents spare := by
  obtain ⟨x, spare, he, hs⟩ := popLoop_spec q h [] 0
  exact ⟨x, spare, by simpa [pop] using he, by simp [contents, hs]⟩

end StackFromQueues
end CLRS.Elementary
