import Mathlib.Data.Nat.Basic
namespace CLRS.Multithreaded.Dynamics

inductive Plan
  | empty
  | strand
  | seq (first second : Plan)
  | fork (left right : Plan)
  deriving Repr

def Plan.work : Plan → ℕ
  | .empty => 0
  | .strand => 1
  | .seq l r | .fork l r => l.work + r.work

def Plan.span : Plan → ℕ
  | .empty => 0
  | .strand => 1
  | .seq l r => l.span + r.span
  | .fork l r => max l.span r.span

theorem Plan.span_le_work (p : Plan) : p.span ≤ p.work := by
  induction p with
  | empty | strand => decide
  | seq l r il ir => exact Nat.add_le_add il ir
  | fork l r il ir =>
    simp only [Plan.span, Plan.work, Nat.max_le]
    omega

def Plan.serial : ℕ → Plan
  | 0 => .empty
  | n+1 => .seq .strand (serial n)

@[simp] theorem Plan.work_serial (n : ℕ) : (serial n).work = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [serial, work, ih, Nat.add_comm]

@[simp] theorem Plan.span_serial (n : ℕ) : (serial n).span = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [serial, span, ih, Nat.add_comm]

def fibPlan (reverse : Bool) : ℕ → Plan
  | 0 | 1 => .strand
  | n+2 =>
    let a := fibPlan reverse (n+1)
    let b := fibPlan reverse n
    .seq .strand (.seq (if reverse then .fork b a else .fork a b) .strand)

theorem fib_spawn_order (n : ℕ) :
    (fibPlan true n).work = (fibPlan false n).work ∧
    (fibPlan true n).span = (fibPlan false n).span := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨rfl,rfl⟩
  | one => exact ⟨rfl,rfl⟩
  | more n ih ih' =>
    simp [fibPlan, Plan.work, Plan.span, ih.1, ih.2, ih'.1, ih'.2, Nat.add_comm, max_comm]

structure RaceState where
  cell : ℕ
  a : ℕ
  b : ℕ

inductive Event | readA | readB | writeA | writeB

def RaceState.apply : RaceState → Event → RaceState
  | s, .readA => { s with a := s.cell }
  | s, .readB => { s with b := s.cell }
  | s, .writeA => { s with cell := s.a+1 }
  | s, .writeB => { s with cell := s.b+1 }

def incrementTrace (start : ℕ) (events : List Event) : ℕ :=
  (events.foldl RaceState.apply ⟨start,0,0⟩).cell

theorem lost_update (initial : ℕ) :
    incrementTrace initial [.readA,.readB,.writeA,.writeB] = initial+1 ∧
    incrementTrace initial [.readA,.writeA,.readB,.writeB] = initial+2 := ⟨rfl,rfl⟩

end CLRS.Multithreaded.Dynamics
