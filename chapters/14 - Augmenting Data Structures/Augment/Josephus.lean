import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log

namespace CLRS.Augment.Josephus

/-- Starting at a designated head, skip m−1 people, remove the next
person, then repeat from that person's surviving successor. -/
def circle (m : ℕ) : ℕ → List α → List α
  | 0, _ => []
  | n+1, xs =>
    match xs.rotate (m-1) with
    | [] => []
    | x :: rest => x :: circle m n rest

theorem circle_perm (m : ℕ) (n : ℕ) (xs : List α) (h : xs.length = n) :
    (circle m n xs).Perm xs := by
  induction n generalizing xs with
  | zero => simp [circle, List.length_eq_zero_iff.mp h]
  | succ n ih =>
    rw [circle]
    generalize e : xs.rotate (m - 1) = ys
    have pe : ys.Perm xs := e ▸ List.rotate_perm xs (m - 1)
    have hl := pe.length_eq.trans h
    cases ys with
    | nil => simp at hl
    | cons x ys =>
      exact (List.Perm.cons x (ih ys (Nat.succ.inj hl))).trans pe

/-- Linear-time fixed-step implementation. The rear list is stored reversed.
A single transfer can be long, but each rerouted person is transferred only once
between the time it is moved to the rear and the time it reaches the front. -/
structure Queue (α : Type*) where
  front : List α
  rear : List α

def Queue.view (q : Queue α) := q.front ++ q.rear.reverse

def Queue.potential (q : Queue α) := q.rear.length

def Queue.push (q : Queue α) (x : α) : Queue α := ⟨q.front, x :: q.rear⟩

def Queue.pop (q : Queue α) : Option (α × Queue α) × ℕ :=
  match q.front with
  | x :: xs => (some (x, ⟨xs, q.rear⟩), 1)
  | [] => match q.rear.reverse with
    | [] => (none, 0)
    | x :: xs => (some (x, ⟨xs, []⟩), q.rear.length + 1)

@[simp] theorem push_view (q : Queue α) (x : α) :
    (q.push x).view = q.view ++ [x] := by
  simp [Queue.push, Queue.view, List.append_assoc]

@[simp] theorem push_potential (q : Queue α) (x : α) :
    (q.push x).potential = q.potential + 1 := rfl

theorem pop_view (q : Queue α) :
    (q.pop).1.map (fun p => (p.1, p.2.view)) =
      (match q.view with | [] => none | x :: xs => some (x, xs)) := by
  obtain ⟨f,r⟩ := q
  cases f with
  | nil => cases e : r.reverse <;> simp [Queue.pop, Queue.view, e]
  | cons x xs => simp [Queue.pop, Queue.view]

theorem pop_charge (q : Queue α) (x : α) (q' : Queue α)
    (h : q.pop.1 = some (x,q')) :
    q.pop.2 + q'.potential ≤ q.potential + 1 := by
  obtain ⟨f,r⟩ := q
  cases f with
  | nil =>
    cases e : r.reverse with
    | nil => simp [Queue.pop, e] at h
    | cons y ys =>
      simp only [Queue.pop, e, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [Queue.pop, Queue.potential, e]
  | cons y ys =>
    simp only [Queue.pop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [Queue.pop, Queue.potential, Nat.add_comm]

theorem pop_none_work (q : Queue α) (h : q.pop.1 = none) : q.pop.2 = 0 := by
  obtain ⟨f,r⟩ := q
  cases f with
  | nil => cases e : r.reverse <;> simp [Queue.pop,e] at h ⊢
  | cons x xs => simp [Queue.pop] at h

/-- One step past a surviving person. -/
def Queue.turn (q : Queue α) : Queue α × ℕ :=
  let p := q.pop
  match p.1 with
  | none => (q, 0)
  | some (x,r) => (r.push x, p.2+1)

theorem turn_view (q : Queue α) : q.turn.1.view = q.view.rotate 1 := by
  have spec := pop_view q
  unfold Queue.turn
  cases e : q.pop.1 with
  | none =>
    cases hq : q.view with
    | nil => simp [e, hq]
    | cons x rest => simp [e, hq] at spec
  | some p =>
    obtain ⟨x,r⟩ := p
    have hq : q.view = x :: r.view := by
      cases eq : q.view with
      | nil => simp [e, eq] at spec
      | cons y ys => simpa [e, eq, Prod.mk.injEq] using spec.symm
    simp [e, hq]

theorem turn_charge (q : Queue α) :
    q.turn.2 + q.turn.1.potential ≤ q.potential + 3 := by
  unfold Queue.turn
  cases e : q.pop.1 with
  | none => simp [e]
  | some p =>
    obtain ⟨x,r⟩ := p
    have h := pop_charge q x r e
    simp only [e, push_potential]
    omega

def Queue.advance : ℕ → Queue α → Queue α × ℕ
  | 0, q => (q,0)
  | j+1, q =>
    let p := q.turn
    let r := Queue.advance j p.1
    (r.1, p.2 + r.2)

theorem advance_view (q : Queue α) (j : ℕ) :
    (q.advance j).1.view = q.view.rotate j := by
  induction j generalizing q with
  | zero => simp [Queue.advance]
  | succ j ih =>
    simp [Queue.advance, ih, turn_view, List.rotate_rotate, Nat.add_comm]

theorem advance_charge (q : Queue α) (j : ℕ) :
    (q.advance j).2 + (q.advance j).1.potential ≤ q.potential + 3*j := by
  induction j generalizing q with
  | zero => simp [Queue.advance]
  | succ j ih =>
    have h₁ := turn_charge q
    have h₂ := ih q.turn.1
    simp only [Queue.advance]
    omega

def queueRun (m : ℕ) : ℕ → Queue α → List α × ℕ
  | 0, _ => ([],0)
  | n+1, q =>
    let a := q.advance (m-1)
    let p := a.1.pop
    match p.1 with
    | none => ([],a.2+p.2)
    | some (x,r) =>
      let out := queueRun m n r
      (x :: out.1, a.2 + p.2 + out.2)

theorem queueRun_correct (m n : ℕ) (q : Queue α) :
    (queueRun m n q).1 = circle m n q.view := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    let a := q.advance (m-1)
    have spec := pop_view a.1
    have eview : a.1.view = q.view.rotate (m-1) := advance_view q (m-1)
    change (match a.1.pop.1 with
      | none => ([], a.2 + a.1.pop.2)
      | some (x,r) => (x :: (queueRun m n r).1, a.2 + a.1.pop.2 + (queueRun m n r).2)).1 =
      circle m (n+1) q.view
    rw [circle, ← eview]
    cases ep : a.1.pop.1 with
    | none =>
      cases eq : a.1.view with
      | nil => rfl
      | cons x rest => simp [ep, eq] at spec
    | some pair =>
      obtain ⟨x,r⟩ := pair
      have eq : a.1.view = x :: r.view := by
        cases e : a.1.view with
        | nil => simp [e, ep] at spec
        | cons y ys => simpa [e, ep, Prod.mk.injEq] using spec.symm
      simp [eq, ih]

theorem queueRun_charge (m n : ℕ) (q : Queue α) :
    (queueRun m n q).2 ≤ q.potential + n * (3*(m-1) + 1) := by
  induction n generalizing q with
  | zero => simp [queueRun]
  | succ n ih =>
    let a := q.advance (m-1)
    have h₁ : a.2 + a.1.potential ≤ q.potential + 3*(m-1) := advance_charge q (m-1)
    change (match a.1.pop.1 with
      | none => ([], a.2 + a.1.pop.2)
      | some (x,r) => (x :: (queueRun m n r).1, a.2 + a.1.pop.2 + (queueRun m n r).2)).2 ≤ _
    rw [Nat.succ_mul]
    cases ep : a.1.pop.1 with
    | none =>
      have hz := pop_none_work a.1 ep
      simp only [hz, Nat.add_zero]
      omega
    | some p =>
      obtain ⟨x,r⟩ := p
      have h₂ := pop_charge a.1 x r ep
      have h₃ := ih r
      simp only []
      omega

def people (n : ℕ) := List.range' 1 n

def linked (n m : ℕ) := queueRun m n ⟨people n, []⟩

theorem linked_correct (n m : ℕ) : (linked n m).1 = circle m n (people n) := by
  simpa [linked, Queue.view] using queueRun_correct m n (⟨people n,[]⟩ : Queue Nat)

theorem linked_perm (n m : ℕ) : (linked n m).1.Perm (people n) := by
  rw [linked_correct]
  exact circle_perm m n (people n) (by simp [people])

/-- Queue pointer work plus construction of the initial list. -/
theorem linked_work (n m : ℕ) :
    (linked n m).2 + n ≤ n * (3*(m-1) + 2) := by
  have h := queueRun_charge m n (⟨people n, []⟩ : Queue Nat)
  have he : (linked n m).2 ≤ n * (3*(m-1)+1) := by simpa [linked, Queue.potential] using h
  rw [show 3*(m-1)+2 = (3*(m-1)+1)+1 by omega, Nat.mul_succ]
  omega

theorem linked_example : (linked 7 3).1 = [3,6,2,7,5,1,4] := by decide

/-- Record the starting position as an index in a fixed-order list. After
erasing the victim, its successor occupies that same index, with wraparound. -/
def indexed (m : ℕ) : ℕ → List α → ℕ → List α
  | 0, _, _ => []
  | n+1, xs, start =>
    let j := (start+(m-1)) % xs.length
    match xs[j]? with
    | none => []
    | some x => x :: indexed m n (xs.eraseIdx j) j

theorem rotate_split {xs : List α} {i : ℕ} (h : i < xs.length) :
    xs.rotate i = xs[i] :: (xs.eraseIdx i).rotate i := by
  have rest : (xs.eraseIdx i).rotate i = xs.drop (i+1) ++ xs.take i := by
    rw [List.eraseIdx_eq_take_drop_succ]
    simpa only [List.length_take_of_le h.le] using
      List.rotate_append_length_eq (xs.take i) (xs.drop (i+1))
  rw [List.rotate_eq_drop_append_take h.le, List.drop_eq_getElem_cons h, rest]
  rfl

theorem indexed_correct (m n : ℕ) (xs : List α) (start : ℕ) :
    indexed m n xs start = circle m n (xs.rotate start) := by
  induction n generalizing xs start with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [indexed, circle]
    | cons x rest =>
      let xs := x :: rest
      change indexed m (n+1) xs start = circle m (n+1) (xs.rotate start)
      have pos : 0 < xs.length := by simp [xs]
      let j := (start+(m-1)) % xs.length
      have h : j < xs.length := Nat.mod_lt _ pos
      rw [circle, List.rotate_rotate, ← List.rotate_mod xs (start+(m-1))]
      change indexed m (n+1) xs start = (match xs.rotate j with
        | [] => []
        | y :: ys => y :: circle m n ys)
      rw [rotate_split h]
      change (match xs[j]? with
        | none => []
        | some y => y :: indexed m n (xs.eraseIdx j) j) = _
      rw [List.getElem?_eq_getElem h]
      simp only [ih]

theorem indexed_linked (n m : ℕ) :
    indexed m n (people n) 0 = (linked n m).1 := by
  simpa [linked_correct] using indexed_correct m n (people n) 0


end CLRS.Augment.Josephus
