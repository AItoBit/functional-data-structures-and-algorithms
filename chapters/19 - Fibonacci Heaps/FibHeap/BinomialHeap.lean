import FibHeap.Binomial
import Mathlib.Data.Nat.Bits

/-! CLRS 19-2. Binary addition on rank-indexed root slots. -/
namespace CLRS.FibHeap.Binomial

abbrev Digits (α : Type) := List (Option (Tree α))

def GoodSlot (i : ℕ) (s : Option (Tree α)) : Prop :=
  ∀ t, s = some t → Rank i t

@[simp] theorem good_none (i : ℕ) : GoodSlot i (none : Option (Tree α)) := by
  intro t h
  contradiction

@[simp] theorem good_some (i : ℕ) (t : Tree α) : GoodSlot i (some t) ↔ Rank i t := by
  simp [GoodSlot]

def Good (i : ℕ) : Digits α → Prop
  | [] => True
  | s::ss => GoodSlot i s ∧ Good (i+1) ss

def slotKeys (s : Option (Tree α)) := s.elim [] keys

def contents : Digits α → List α
  | [] => []
  | s::ss => slotKeys s ++ contents ss

def tick [LinearOrder α] : Option (Tree α) → Option (Tree α) → Option (Tree α) →
    Option (Tree α) × Option (Tree α)
  | none, none, b => (b,none)
  | none, a, none => (a,none)
  | c, none, none => (c,none)
  | none, some a, some b => (none,some (link a b))
  | some c, none, some b => (none,some (link c b))
  | some c, some a, none => (none,some (link c a))
  | some c, some a, some b => (some c,some (link a b))

theorem tick_good [LinearOrder α] (i : ℕ) {c a b : Option (Tree α)}
    (hc : GoodSlot i c) (ha : GoodSlot i a) (hb : GoodSlot i b) :
    GoodSlot i (tick c a b).1 ∧ GoodSlot (i+1) (tick c a b).2 := by
  cases c <;> cases a <;> cases b <;> simp [tick] at *
  all_goals first
    | assumption
    | exact rank_link (by assumption) (by assumption)
    | exact ⟨by assumption, rank_link (by assumption) (by assumption)⟩

theorem tick_contents [LinearOrder α] (c a b : Option (Tree α)) :
    (slotKeys (tick c a b).1 ++ slotKeys (tick c a b).2).Perm
      (slotKeys c ++ slotKeys a ++ slotKeys b) := by
  cases c <;> cases a <;> cases b <;> simp [tick,slotKeys]
  · apply keys_link
  · apply keys_link
  · apply keys_link
  · exact (keys_link _ _).append_left _

/-- Each tick consumes one root slot of each input and forwards at most
one carry, precisely as in ordinary binary addition. -/
def add [LinearOrder α] (c : Option (Tree α)) (a b : Digits α) : Digits α :=
  match a,b with
  | [], [] => c.toList.map some
  | x::xs, [] =>
    let p := tick c x none
    p.1 :: add p.2 xs []
  | [], y::ys =>
    let p := tick c none y
    p.1 :: add p.2 [] ys
  | x::xs, y::ys =>
    let p := tick c x y
    p.1 :: add p.2 xs ys
termination_by a.length+b.length

theorem add_good [LinearOrder α] (a b : Digits α) (c : Option (Tree α)) (i : ℕ)
    (ha : Good i a) (hb : Good i b) (hc : GoodSlot i c) : Good i (add c a b) := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      cases c <;> simp [add,Good] at *
      exact hc
    | cons y ys =>
      have h := tick_good i hc (good_none _) hb.1
      rw [add]
      exact ⟨h.1, add_good [] ys _ _ trivial hb.2 h.2⟩
  | cons x xs =>
    cases b with
    | nil =>
      have h := tick_good i hc ha.1 (good_none _)
      rw [add]
      exact ⟨h.1, add_good xs [] _ _ ha.2 trivial h.2⟩
    | cons y ys =>
      have h := tick_good i hc ha.1 hb.1
      rw [add]
      exact ⟨h.1, add_good xs ys _ _ ha.2 hb.2 h.2⟩
termination_by a.length+b.length

private theorem braid (a b c d : List α) : (a ++ b ++ (c++d)).Perm
    ((a++c) ++ (b++d)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=b) (l₂:=c)).append_left a |>.append_right d

theorem add_contents [LinearOrder α] (c : Option (Tree α)) (a b : Digits α) :
    (contents (add c a b)).Perm (slotKeys c ++ contents a ++ contents b) := by
  match a,b with
  | [], [] => cases c <;> simp [add,contents,slotKeys]
  | x::xs, [] =>
    rw [add]
    simp only [contents,List.append_nil]
    have h := add_contents (tick c x none).2 xs []
    simp only [contents,List.append_nil] at h
    apply (h.append_left _).trans
    rw [← List.append_assoc, ← List.append_assoc]
    simpa [slotKeys] using (tick_contents c x none).append_right (contents xs)
  | [], y::ys =>
    rw [add]
    simp only [contents,List.append_nil]
    have h := add_contents (tick c none y).2 [] ys
    simp only [contents,List.append_nil] at h
    apply (h.append_left _).trans
    rw [← List.append_assoc, ← List.append_assoc]
    simpa [slotKeys] using (tick_contents c none y).append_right (contents ys)
  | x::xs,y::ys =>
    rw [add]
    simp only [contents]
    have h := add_contents (tick c x y).2 xs ys
    apply (h.append_left _).trans
    have q := (tick_contents c x y).append_right (contents xs ++ contents ys)
    have r := (braid (slotKeys c ++ slotKeys x) (slotKeys y) (contents xs) (contents ys))
    exact (by simpa only [List.append_assoc] using q.trans r)
termination_by a.length+b.length

def merge [LinearOrder α] (a b : Digits α) := add none a b

def empty : Digits α := []

def insert [LinearOrder α] (k : α) (h : Digits α) :=
  merge [some (.node k [])] h

theorem merge_good [LinearOrder α] {a b : Digits α} (ha : Good 0 a) (hb : Good 0 b) :
    Good 0 (merge a b) := add_good a b _ _ ha hb (good_none _)

theorem merge_contents [LinearOrder α] (a b : Digits α) :
    (contents (merge a b)).Perm (contents a ++ contents b) := by
  simpa [merge,slotKeys] using add_contents none a b

theorem insert_good [LinearOrder α] (k : α) (h : Digits α) (g : Good 0 h) :
    Good 0 (insert k h) := by
  exact merge_good ⟨(good_some 0 _).mpr (.singleton _),trivial⟩ g

theorem insert_contents [LinearOrder α] (k : α) (h : Digits α) :
    (contents (insert k h)).Perm (k :: contents h) :=
  merge_contents _ _

def flags (d : Digits α) : ℕ :=
  match d with
  | [] => 0
  | s::ss => Nat.bit s.isSome (flags ss)

theorem contents_size (d : Digits α) (i : ℕ) (h : Good i d) :
    (contents d).length = 2^i * flags d := by
  induction d generalizing i with
  | nil => simp [contents,flags]
  | cons s ss ih =>
    obtain ⟨hp,ht⟩ := h
    rw [contents, List.length_append, ih _ ht, pow_succ]
    cases s with
    | none => simp [slotKeys, flags, Nat.bit, Nat.mul_assoc]
    | some t =>
      rw [show (slotKeys (some t)).length = 2^i from rank_size (hp _ rfl)]
      simp [flags, Nat.bit, Nat.mul_add, Nat.mul_assoc, Nat.add_comm]

theorem bit_profile (d : Digits α) (j : ℕ) :
    (flags d).testBit j = (d[j]?.getD none).isSome := by
  induction d generalizing j with
  | nil => simp [flags]
  | cons s ss ih =>
    cases j with
    | zero => simp [flags,Nat.testBit_bit_zero]
    | succ j => simpa [flags,Nat.testBit_bit_succ] using ih j

theorem size_profile (d : Digits α) (h : Good 0 d) (j : ℕ) :
    (contents d).length.testBit j = (d[j]?.getD none).isSome := by
  simpa [contents_size d 0 h] using bit_profile d j

def rootCount (d : Digits α) := (d.filter Option.isSome).length

theorem count_le (d : Digits α) : rootCount d ≤ d.length :=
  List.length_filter_le _ _

/-- Exact number of addition ticks with one extra carry slot permitted. -/
theorem count_exponential (d : Digits α) : 2^(rootCount d) ≤ flags d+1 := by
  induction d with
  | nil => simp [rootCount,flags]
  | cons s ss ih =>
    cases s with
    | none =>
      simpa [rootCount, flags, Nat.bit] using ih.trans (show flags ss + 1 ≤ 2 * flags ss + 1 by omega)
    | some t =>
      simp only [rootCount, List.filter_cons, Option.isSome_some, if_true, List.length_cons] at *
      simp [flags, Nat.bit, pow_succ]
      omega

theorem logarithmic_roots (d : Digits α) (h : Good 0 d) :
    rootCount d ≤ Nat.log 2 (contents d).length + 1 := by
  have bound := Nat.le_log_of_pow_le (by decide : 1 < 2) (count_exponential d)
  have size : (contents d).length = flags d := by simpa using contents_size d 0 h
  rw [size]
  by_cases z : flags d = 0
  · simpa [z] using Nat.le_trans bound (by simp [z])
  · have le := Nat.log_mono_right (b:=2) (show flags d + 1 ≤ flags d * 2 by omega)
    rw [Nat.log_mul_base (by decide) z] at le
    exact bound.trans le

def ticks (a b : Digits α) : ℕ := max a.length b.length + 1

theorem add_length [LinearOrder α] (c : Option (Tree α)) (a b : Digits α) :
    (add c a b).length ≤ ticks a b := by
  match a,b with
  | [],[] => cases c <;> simp [add,ticks]
  | x::xs,[] =>
    have h := add_length (tick c x none).2 xs []
    rw [add]
    simp [ticks] at *
    omega
  | [],y::ys =>
    have h := add_length (tick c none y).2 [] ys
    rw [add]
    simp [ticks] at *
    omega
  | x::xs,y::ys =>
    have h := add_length (tick c x y).2 xs ys
    rw [add]
    simp [ticks] at *
    omega
termination_by a.length+b.length

end CLRS.FibHeap.Binomial
