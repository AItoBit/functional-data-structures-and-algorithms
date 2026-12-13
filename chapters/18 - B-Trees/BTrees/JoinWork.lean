import BTrees.Join

namespace CLRS.BTrees.Join

/-- Count the spine nodes visited by the directional joins, including the
node at which the two trees meet. Every overflowing node makes a constant
number of new nodes. -/
def rightVisits : (d : Nat) → Tree α (h+d) → Nat
  | 0, _ => 1
  | d+1, .two _ _ b => 1 + rightVisits d b
  | d+1, .three _ _ _ _ c => 1 + rightVisits d c
  | d+1, .four _ _ _ _ _ _ e => 1 + rightVisits d e

def leftVisits : (d : Nat) → Tree α (h+d) → Nat
  | 0, _ => 1
  | d+1, .two a _ _ => 1 + leftVisits d a
  | d+1, .three a _ _ _ _ => 1 + leftVisits d a
  | d+1, .four a _ _ _ _ _ _ => 1 + leftVisits d a

theorem rightVisits_eq (d : Nat) (t : Tree α (h+d)) : rightVisits d t = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases t <;> simp only [rightVisits, ih] <;> omega

theorem leftVisits_eq (d : Nat) (t : Tree α (h+d)) : leftVisits d t = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases t <;> simp only [leftVisits, ih] <;> omega

def joinVisits (l : Tree α h) (r : Tree α k) : Nat :=
  if le : k ≤ h then
    rightVisits (h-k) ((Nat.add_sub_of_le le).symm ▸ l)
  else
    leftVisits (k-h) ((Nat.add_sub_of_le (Nat.le_of_not_ge le)).symm ▸ r)

theorem joinVisits_eq (l : Tree α h) (r : Tree α k) :
    joinVisits l r = 1 + (h-k) + (k-h) := by
  by_cases le : k ≤ h
  · rw [joinVisits, dif_pos le, rightVisits_eq]
    omega
  · rw [joinVisits, dif_neg le, leftVisits_eq]
    omega

/-- Bound the cost of a sequence of join steps by telescoping the increase
in the accumulator's height. Each sibling may be at most `slack` levels
shorter than the current accumulator. -/
inductive JoinChain (slack : Nat) : Nat → Nat → Nat → Nat → Prop
  | nil : JoinChain slack h h 0 0
  | cons : h ≤ k + slack → max h k ≤ j →
      JoinChain slack j z n work →
      JoinChain slack h z (n+1) (1 + (h-k) + (k-h) + work)

theorem joinChain_bound {slack h z n work : Nat} (trace : JoinChain slack h z n work) :
    work + h ≤ z + (slack+1)*n := by
  induction trace with
  | nil => simp
  | cons slackBound nextBound tail ih =>
    rw [Nat.mul_succ]
    have h' := (Nat.le_max_left _ _).trans nextBound
    have k' := (Nat.le_max_right _ _).trans nextBound
    omega

end CLRS.BTrees.Join
