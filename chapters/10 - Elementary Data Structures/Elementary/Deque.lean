import Elementary.Stack

namespace CLRS.Elementary.Deque

/-- Wrap once. The caller advances by at most one revolution. -/
def address (n head offset : ℕ) :=
  if head + offset < n then head + offset else head + offset - n

theorem address_lt {n h i : ℕ} (hh : h < n) (hi : i < n) : address n h i < n := by
  unfold address
  split <;> omega

theorem address_inj {n h i j : ℕ} (_hh : h < n) (hi : i < n) (hj : j < n)
    (eq : address n h i = address n h j) : i = j := by
  unfold address at eq
  split at eq <;> split at eq <;> omega

def prev (n h : ℕ) := if h = 0 then n - 1 else h - 1

theorem prev_lt {n h : ℕ} (hh : h < n) : prev n h < n := by
  unfold prev
  split <;> omega

theorem address_shift {n h i : ℕ} (hh : h < n) (hi : i + 1 < n) :
    address n (address n h 1) i = address n h (i + 1) := by
  unfold address
  split <;> split <;> split <;> omega

theorem address_prev {n h i : ℕ} (hh : h < n) (hi : i + 1 < n) :
    address n (prev n h) (i + 1) = address n h i := by
  unfold prev address
  split <;> split <;> split <;> omega

structure State (α : Type*) where
  cells : ℕ → α
  head : ℕ
  size : ℕ

def Valid (n : ℕ) (s : State α) := s.head < n ∧ s.size ≤ n

def empty (default : α) : State α := ⟨fun _ => default, 0, 0⟩

def read (n : ℕ) (s : State α) (offset : ℕ) : α := s.cells (address n s.head offset)

/-- Logical contents read from the head, independently of physical wraparound. -/
def contents (n : ℕ) (s : State α) : List α := List.ofFn fun i : Fin s.size => read n s i

@[simp] theorem contents_length (n : ℕ) (s : State α) : (contents n s).length = s.size := by
  simp [contents]

@[simp] theorem contents_get (n : ℕ) (s : State α) (i : ℕ)
    (hi : i < (contents n s).length) : (contents n s)[i] = read n s i := by
  simp [contents]

def pushBack (n : ℕ) (s : State α) (x : α) : Access (State α) :=
  if s.size < n then .ok ⟨Function.update s.cells (address n s.head s.size) x,
    s.head, s.size + 1⟩ else .overflow

def pushFront (n : ℕ) (s : State α) (x : α) : Access (State α) :=
  if s.size < n then
    let h := prev n s.head
    .ok ⟨Function.update s.cells h x, h, s.size + 1⟩
  else .overflow

def popBack (n : ℕ) (s : State α) : Access (α × State α) :=
  if s.size = 0 then .underflow else
    .ok (read n s (s.size - 1), ⟨s.cells, s.head, s.size - 1⟩)

def popFront (n : ℕ) (s : State α) : Access (α × State α) :=
  if s.size = 0 then .underflow else
    .ok (read n s 0, ⟨s.cells, address n s.head 1, s.size - 1⟩)

theorem pushBack_spec {n : ℕ} (s : State α) (x : α) (hs : Valid n s) (h : s.size < n) :
    ∃ t, pushBack n s x = .ok t ∧ Valid n t ∧ contents n t = contents n s ++ [x] := by
  let t : State α := ⟨Function.update s.cells (address n s.head s.size) x, s.head, s.size+1⟩
  refine ⟨t, if_pos h, ⟨hs.1, by change s.size + 1 ≤ n; have := hs.2; omega⟩, ?_⟩
  apply List.ext_getElem
  · simp [t]
  · intro i hi hj
    rw [contents_get]
    by_cases q : i < s.size
    · rw [List.getElem_append_left (by simpa using q), contents_get]
      change Function.update s.cells (address n s.head s.size) x (address n s.head i) = _
      rw [Function.update_of_ne (fun eq => (by omega : i ≠ s.size)
        (address_inj hs.1 (by omega) h eq))]
      rfl
    · have eq : i = s.size := by simp [t] at hi; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp [read, t]

theorem pushFront_spec {n : ℕ} (s : State α) (x : α) (hs : Valid n s) (h : s.size < n) :
    ∃ t, pushFront n s x = .ok t ∧ Valid n t ∧ contents n t = x :: contents n s := by
  let p := prev n s.head
  let t : State α := ⟨Function.update s.cells p x, p, s.size+1⟩
  have hp : p < n := prev_lt hs.1
  have hz : address n p 0 = p := by simp [address, hp]
  refine ⟨t, if_pos h, ⟨hp, by change s.size + 1 ≤ n; have := hs.2; omega⟩, ?_⟩
  apply List.ext_getElem
  · simp [t, Nat.add_comm]
  · intro i hi hj
    rw [contents_get]
    cases i with
    | zero => simpa [read, t] using (show Function.update s.cells p x (address n p 0) = x by rw [hz, Function.update_self])
    | succ i =>
      have hi' : i + 1 < n := by simp [t] at hi; omega
      simp only [List.getElem_cons_succ, contents_get]
      change Function.update s.cells p x (address n p (i + 1)) = _
      rw [Function.update_of_ne (fun eq => (by omega : i + 1 ≠ 0)
          (address_inj hp hi' (by omega) (eq.trans hz.symm))), address_prev hs.1 hi']
      rfl

theorem popBack_spec {n : ℕ} (s : State α) (hs : Valid n s) (h : s.size ≠ 0) :
    ∃ x t, popBack n s = .ok (x,t) ∧ Valid n t ∧ contents n s = contents n t ++ [x] := by
  let t : State α := ⟨s.cells, s.head, s.size-1⟩
  refine ⟨read n s (s.size-1), t, if_neg h, ⟨hs.1, by change s.size-1 ≤ n; have := hs.2; omega⟩, ?_⟩
  apply List.ext_getElem
  · simp [t]; omega
  · intro i hi hj
    rw [contents_get]
    by_cases q : i < s.size-1
    · rw [List.getElem_append_left (by simpa [t] using q), contents_get]
      rfl
    · have eq : i = s.size - 1 := by simp at hi; omega
      subst i
      rw [List.getElem_append_right (by simp [t])]
      simp [t]

theorem popFront_spec {n : ℕ} (s : State α) (hs : Valid n s) (h : s.size ≠ 0) :
    ∃ x t, popFront n s = .ok (x,t) ∧ Valid n t ∧ contents n s = x :: contents n t := by
  let t : State α := ⟨s.cells, address n s.head 1, s.size-1⟩
  have ht : t.head < n := by
    change address n s.head 1 < n
    have := hs.1
    unfold address
    split <;> omega
  refine ⟨read n s 0, t, if_neg h, ⟨ht, by change s.size-1 ≤ n; have := hs.2; omega⟩, ?_⟩
  apply List.ext_getElem
  · simp [t]; omega
  · intro i hi hj
    rw [contents_get]
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i + 1 < n := by have := hs.2; simp at hi; omega
      simp only [List.getElem_cons_succ, contents_get]
      exact congrArg s.cells (address_shift hs.1 hi').symm

theorem full {n : ℕ} (s : State α) (h : n ≤ s.size) (x : α) :
    pushBack n s x = .overflow ∧ pushFront n s x = .overflow := by
  simp [pushBack, pushFront, Nat.not_lt_of_ge h]

theorem underflow (n : ℕ) (s : State α) (h : s.size = 0) :
    popBack n s = .underflow ∧ popFront n s = .underflow := by
  simp [popBack, popFront, h]

/-- Number of indexed cell accesses, counting a successful update as one write. -/
def accesses : Access α → ℕ
  | .ok _ => 1
  | _ => 0

theorem accesses_le_one (r : Access α) : accesses r ≤ 1 := by cases r <;> simp [accesses]

abbrev enqueue := @pushBack
abbrev dequeue := @popFront

def trace (capacity : ℕ) (s : State α) : List (Stack.Command α) → List (List α)
  | [] => []
  | c :: cs =>
    match (match c with
      | .push x => enqueue capacity s x
      | .pop => match dequeue capacity s with
        | .ok (_, t) => .ok t
        | .overflow => .overflow
        | .underflow => .underflow) with
    | .ok t => contents capacity t :: trace capacity t cs
    | _ => []

theorem exercise_queue :
    trace 6 (empty 0) [.push 4, .push 1, .push 3, .pop, .push 8, .pop] =
      [[4], [4, 1], [4, 1, 3], [1, 3], [1, 3, 8], [3, 8]] := by decide

end CLRS.Elementary.Deque
