import Elementary.Deque

namespace CLRS.Elementary.Queue

structure State (α : Type*) where
  cells : ℕ → α
  head : ℕ
  tail : ℕ

def distance (n h t : ℕ) := if h ≤ t then t - h else n - h + t

def Valid (n : ℕ) (s : State α) := s.head < n ∧ s.tail < n

def empty (default : α) : State α := ⟨fun _ => default, 0, 0⟩

def advance (n i : ℕ) := Deque.address n i 1

def enqueue (n : ℕ) (s : State α) (x : α) : Access (State α) :=
  if advance n s.tail = s.head then .overflow
  else .ok ⟨Function.update s.cells s.tail x, s.head, advance n s.tail⟩

def dequeue (n : ℕ) (s : State α) : Access (α × State α) :=
  if s.head = s.tail then .underflow
  else .ok (s.cells s.head, ⟨s.cells, advance n s.head, s.tail⟩)

def view (n : ℕ) (s : State α) : Deque.State α :=
  ⟨s.cells, s.head, distance n s.head s.tail⟩

def contents (n : ℕ) (s : State α) := Deque.contents n (view n s)

theorem distance_lt {n h t : ℕ} (hh : h < n) (ht : t < n) : distance n h t < n := by
  unfold distance
  split <;> omega

theorem at_distance {n h t : ℕ} (hh : h < n) (ht : t < n) :
    Deque.address n h (distance n h t) = t := by
  unfold distance Deque.address
  split <;> split <;> omega

theorem advance_lt {n i : ℕ} (hi : i < n) : advance n i < n := by
  unfold advance Deque.address
  split <;> omega

theorem full_iff {n h t : ℕ} (hh : h < n) (ht : t < n) :
    advance n t = h ↔ distance n h t = n - 1 := by
  unfold advance Deque.address distance
  split <;> split <;> omega

theorem empty_iff {n h t : ℕ} (hh : h < n) :
    distance n h t = 0 ↔ h = t := by
  unfold distance
  split <;> omega

theorem distance_enqueue {n h t : ℕ} (hh : h < n) (ht : t < n) (ok : advance n t ≠ h) :
    distance n h (advance n t) = distance n h t + 1 := by
  unfold advance Deque.address at *
  unfold distance
  split at ok <;> split <;> split <;> split <;> omega

theorem distance_dequeue {n h t : ℕ} (hh : h < n) (ht : t < n) (ok : h ≠ t) :
    distance n (advance n h) t = distance n h t - 1 := by
  unfold advance Deque.address distance
  split <;> split <;> split <;> omega

theorem enqueue_spec {n : ℕ} (s : State α) (h : Valid n s) (x : α)
    (ok : advance n s.tail ≠ s.head) :
    ∃ t, enqueue n s x = .ok t ∧ Valid n t ∧ contents n t = contents n s ++ [x] := by
  let t : State α := ⟨Function.update s.cells s.tail x, s.head, advance n s.tail⟩
  have hd := distance_lt h.1 h.2
  have hd' : (view n s).size < n := hd
  obtain ⟨v, hv, _, hc⟩ := Deque.pushBack_spec (view n s) x ⟨h.1, by exact Nat.le_of_lt hd⟩ hd
  refine ⟨t, if_neg ok, ⟨h.1, advance_lt h.2⟩, ?_⟩
  have he : view n t = v := by
    simp only [Deque.pushBack, if_pos hd'] at hv
    cases hv
    unfold view t
    rw [distance_enqueue h.1 h.2 ok, at_distance h.1 h.2]
  simpa only [contents, he] using hc

theorem dequeue_spec {n : ℕ} (s : State α) (h : Valid n s) (ok : s.head ≠ s.tail) :
    ∃ x t, dequeue n s = .ok (x,t) ∧ Valid n t ∧ contents n s = x :: contents n t := by
  let t : State α := ⟨s.cells, advance n s.head, s.tail⟩
  have hd := distance_lt h.1 h.2
  have hz : (view n s).size ≠ 0 := fun eq => ok ((empty_iff h.1).mp eq)
  obtain ⟨x, v, hv, _, hc⟩ := Deque.popFront_spec (view n s) ⟨h.1, by exact Nat.le_of_lt hd⟩ hz
  simp only [Deque.popFront, if_neg hz] at hv
  cases hv
  have he : view n t = ⟨s.cells, advance n s.head, distance n s.head s.tail - 1⟩ := by
    unfold view t
    rw [distance_dequeue h.1 h.2 ok]
  refine ⟨s.cells s.head, t, if_neg ok, ⟨advance_lt h.1, h.2⟩, ?_⟩
  change Deque.contents n (view n s) = _ :: Deque.contents n (view n t)
  rw [he]
  simpa [Deque.read, view, Deque.address, h.1] using hc

theorem enqueue_overflow_iff {n : ℕ} (s : State α) (h : Valid n s) (x : α) :
    enqueue n s x = .overflow ↔ (contents n s).length = n - 1 := by
  unfold enqueue
  split <;> simp_all [contents, view, ← full_iff h.1 h.2]

theorem dequeue_underflow_iff {n : ℕ} (s : State α) (h : Valid n s) :
    dequeue n s = .underflow ↔ contents n s = [] := by
  unfold dequeue
  rw [← List.length_eq_zero_iff, contents, Deque.contents_length]
  change _ ↔ distance n s.head s.tail = 0
  rw [empty_iff h.1]
  split <;> simp_all

def trace (n : ℕ) (s : State α) : List (Stack.Command α) → List (ℕ × ℕ × List α)
  | [] => []
  | c :: cs =>
    match (match c with
      | .push x => enqueue n s x
      | .pop => match dequeue n s with
        | .ok (_, t) => .ok t
        | .overflow => .overflow
        | .underflow => .underflow) with
    | .ok t => (t.head + 1, t.tail + 1, contents n t) :: trace n t cs
    | _ => []

theorem exercise_queue :
    trace 6 (empty 0) [.push 4, .push 1, .push 3, .pop, .push 8, .pop] =
      [(1,2,[4]), (1,3,[4,1]), (1,4,[4,1,3]), (2,4,[1,3]), (2,5,[1,3,8]), (3,5,[3,8])] := by decide

end CLRS.Elementary.Queue
