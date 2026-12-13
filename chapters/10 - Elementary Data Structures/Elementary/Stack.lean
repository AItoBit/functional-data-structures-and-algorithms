import Mathlib.Data.List.Basic

namespace CLRS.Elementary

inductive Access (α : Type*) where
  | ok (value : α)
  | underflow
  | overflow
  deriving DecidableEq, Repr

namespace Stack

structure State (α : Type*) where
  cells : ℕ → α
  top : ℕ

def empty (default : α) : State α := ⟨fun _ => default, 0⟩

def push (capacity : ℕ) (s : State α) (x : α) : Access (State α) :=
  if s.top < capacity then .ok ⟨Function.update s.cells s.top x, s.top + 1⟩ else .overflow

def pop (s : State α) : Access (α × State α) :=
  if s.top = 0 then .underflow else .ok (s.cells (s.top - 1), ⟨s.cells, s.top - 1⟩)

def contents (s : State α) : List α := (List.range s.top).reverse.map s.cells

theorem push_spec (capacity : ℕ) (s : State α) (x : α) (h : s.top < capacity) :
    ∃ t, push capacity s x = .ok t ∧ t.top ≤ capacity ∧ contents t = x :: contents s := by
  refine ⟨_, if_pos h, by change s.top + 1 ≤ capacity; omega, ?_⟩
  simp only [contents, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons,
    Function.update_self, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  exact Function.update_of_ne (by omega) _ _

theorem pop_spec (s : State α) (h : s.top ≠ 0) :
    ∃ x t, pop s = .ok (x, t) ∧ contents s = x :: contents t := by
  refine ⟨_, _, if_neg h, ?_⟩
  have ht : s.top = (s.top - 1) + 1 := by omega
  change (List.range s.top).reverse.map s.cells =
    s.cells (s.top - 1) :: (List.range (s.top - 1)).reverse.map s.cells
  conv_lhs => rw [ht]
  simp [List.range_succ]

theorem pop_empty (s : State α) (h : s.top = 0) : pop s = .underflow := if_pos h

theorem push_full (capacity : ℕ) (s : State α) (x : α) (h : capacity ≤ s.top) :
    push capacity s x = .overflow := if_neg (by omega)

inductive Command (α : Type*) where
  | push (x : α)
  | pop

def execute (capacity : ℕ) (s : State α) : Command α → Access (State α)
  | .push x => push capacity s x
  | .pop => match pop s with
    | .ok (_, t) => .ok t
    | .overflow => .overflow
    | .underflow => .underflow

def trace (capacity : ℕ) (s : State α) : List (Command α) → List (ℕ × List α)
  | [] => []
  | c :: cs =>
    match execute capacity s c with
    | .ok t => (t.top, (List.range capacity).map t.cells) :: trace capacity t cs
    | _ => []

/-- The first coordinate is the one-based top index, or zero when empty.
    Cells above the top retain their previous contents. -/
theorem exercise_push_pop :
    trace 6 (empty 0) [.push 4, .push 1, .push 3, .pop, .push 8, .pop] =
      [(1,[4,0,0,0,0,0]), (2,[4,1,0,0,0,0]), (3,[4,1,3,0,0,0]),
       (2,[4,1,3,0,0,0]), (3,[4,1,8,0,0,0]), (2,[4,1,8,0,0,0])] := by decide

end Stack

namespace SharedStacks

/-- The left stack grows upward from 0, and the right stack grows downward from capacity. -/
structure State (α : Type*) where
  cells : ℕ → α
  leftSize : ℕ
  rightSize : ℕ

def used (s : State α) := s.leftSize + s.rightSize

inductive Side where
  | left
  | right

def push (n : ℕ) (s : State α) (side : Side) (x : α) : Access (State α) :=
  if used s < n then
    match side with
    | .left => .ok ⟨Function.update s.cells s.leftSize x, s.leftSize + 1, s.rightSize⟩
    | .right => .ok ⟨Function.update s.cells (n - s.rightSize - 1) x, s.leftSize, s.rightSize + 1⟩
  else .overflow

def pop (n : ℕ) (s : State α) : Side → Access (α × State α)
  | .left => if s.leftSize = 0 then .underflow else
      .ok (s.cells (s.leftSize - 1), ⟨s.cells, s.leftSize - 1, s.rightSize⟩)
  | .right => if s.rightSize = 0 then .underflow else
      .ok (s.cells (n - s.rightSize), ⟨s.cells, s.leftSize, s.rightSize - 1⟩)

theorem push_bounds (n : ℕ) (s : State α) (side : Side) (x : α) (t : State α)
    (h : push n s side x = .ok t) : used t = used s + 1 ∧ used t ≤ n := by
  unfold push at h
  split at h
  · cases side <;> cases h <;> simp only [used] at * <;> omega
  · contradiction

theorem pop_bounds (n : ℕ) (s : State α) (side : Side) (x : α) (t : State α)
    (h : pop n s side = .ok (x,t)) : used t + 1 = used s := by
  cases side <;> simp only [pop] at h <;> split at h
  all_goals first | contradiction | (cases h; simp only [used]; omega)

theorem left_write (n : ℕ) (s : State α) (x : α) (t : State α)
    (h : push n s .left x = .ok t) :
    t.cells s.leftSize = x ∧ ∀ i ≠ s.leftSize, t.cells i = s.cells i := by
  simp only [push] at h
  split at h
  · cases h
    exact ⟨Function.update_self .., fun _ hi => Function.update_of_ne hi _ _⟩
  · contradiction

theorem right_write (n : ℕ) (s : State α) (x : α) (t : State α)
    (h : push n s .right x = .ok t) :
    t.cells (n - s.rightSize - 1) = x ∧
      ∀ i ≠ n - s.rightSize - 1, t.cells i = s.cells i := by
  simp only [push] at h
  split at h
  · cases h
    exact ⟨Function.update_self .., fun _ hi => Function.update_of_ne hi _ _⟩
  · contradiction

theorem push_overflow_iff (n : ℕ) (s : State α) (side : Side) (x : α)
    (h : used s ≤ n) : push n s side x = .overflow ↔ used s = n := by
  unfold push
  split
  · cases side <;> (simp_all; omega)
  · simp_all; omega

theorem left_push_pop (n : ℕ) (s : State α) (x : α) (h : used s < n) :
    ∃ t, push n s .left x = .ok t ∧
      pop n t .left = .ok (x, { s with cells := t.cells }) ∧
      ∀ i ≥ n - s.rightSize, t.cells i = s.cells i := by
  refine ⟨_, if_pos h, ?_, ?_⟩
  · simp [pop]
  · intro i hi
    have hu := h
    unfold used at hu
    exact Function.update_of_ne (by omega) _ _

theorem right_push_pop (n : ℕ) (s : State α) (x : α) (h : used s < n) :
    ∃ t, push n s .right x = .ok t ∧
      pop n t .right = .ok (x, { s with cells := t.cells }) ∧
      ∀ i < s.leftSize, t.cells i = s.cells i := by
  unfold used at h
  refine ⟨_, if_pos h, ?_, ?_⟩
  · have hc : n - (s.rightSize + 1) = n - s.rightSize - 1 := by omega
    simp [pop]
    rw [hc, Function.update_self]
  · intro i hi
    exact Function.update_of_ne (by omega) _ _

end SharedStacks
end CLRS.Elementary
