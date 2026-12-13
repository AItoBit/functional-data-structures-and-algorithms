import Mathlib.Data.List.Basic

namespace CLRS.FibHeap.Heap234

/-- Leaves contain keys. Internal nodes cache the minimum of their children.
The index records the common distance to a leaf. -/
inductive Tree (α : Type) : Nat → Type where
  | leaf : α → Tree α 0
  | two : α → Tree α h → Tree α h → Tree α (h+1)
  | three : α → Tree α h → Tree α h → Tree α h → Tree α (h+1)
  | four : α → Tree α h → Tree α h → Tree α h → Tree α h → Tree α (h+1)

def small : Tree α h → α
  | .leaf a => a
  | .two a .. | .three a .. | .four a .. => a

def keys : Tree α h → List α
  | .leaf a => [a]
  | .two _ a b => keys a ++ keys b
  | .three _ a b c => keys a ++ keys b ++ keys c
  | .four _ a b c d => keys a ++ keys b ++ keys c ++ keys d

def two [LinearOrder α] (a b : Tree α h) : Tree α (h+1) :=
  .two (min (small a) (small b)) a b

def three [LinearOrder α] (a b c : Tree α h) : Tree α (h+1) :=
  .three (min (small a) (min (small b) (small c))) a b c

def four [LinearOrder α] (a b c d : Tree α h) : Tree α (h+1) :=
  .four (min (small a) (min (small b) (min (small c) (small d)))) a b c d

def Valid [LinearOrder α] : Tree α h → Prop
  | .leaf _ => True
  | .two m a b => m = min (small a) (small b) ∧ Valid a ∧ Valid b
  | .three m a b c => m = min (small a) (min (small b) (small c)) ∧ Valid a ∧ Valid b ∧ Valid c
  | .four m a b c d =>
    m = min (small a) (min (small b) (min (small c) (small d))) ∧ Valid a ∧ Valid b ∧ Valid c ∧ Valid d

@[simp] theorem valid_two [LinearOrder α] (a b : Tree α h) :
    Valid (two a b) ↔ Valid a ∧ Valid b := by simp [Valid,two]
@[simp] theorem valid_three [LinearOrder α] (a b c : Tree α h) :
    Valid (three a b c) ↔ Valid a ∧ Valid b ∧ Valid c := by simp [Valid,three]
@[simp] theorem valid_four [LinearOrder α] (a b c d : Tree α h) :
    Valid (four a b c d) ↔ Valid a ∧ Valid b ∧ Valid c ∧ Valid d := by simp [Valid,four]

@[simp] theorem keys_two [LinearOrder α] (a b : Tree α h) :
    keys (two a b) = keys a ++ keys b := rfl
@[simp] theorem keys_three [LinearOrder α] (a b c : Tree α h) :
    keys (three a b c) = keys a ++ keys b ++ keys c := rfl
@[simp] theorem keys_four [LinearOrder α] (a b c d : Tree α h) :
    keys (four a b c d) = keys a ++ keys b ++ keys c ++ keys d := rfl

theorem min_le_of_le_l [LinearOrder α] {a b k : α} (ha : a ≤ k) : min a b ≤ k :=
  (min_le_left _ _).trans ha
theorem min_le_of_le_r [LinearOrder α] {a b k : α} (hb : b ≤ k) : min a b ≤ k :=
  (min_le_right _ _).trans hb

theorem small_le [LinearOrder α] {t : Tree α h} (v : Valid t) {k : α} (hm : k ∈ keys t) :
    small t ≤ k := by
  induction t with
  | leaf a => simpa [keys,small] using (List.mem_singleton.mp hm).symm.le
  | two m a b ia ib =>
    obtain ⟨eq,va,vb⟩ := v
    rcases List.mem_append.mp hm with ha | hb
    · exact eq ▸ min_le_of_le_l (ia va ha)
    · exact eq ▸ min_le_of_le_r (ib vb hb)
  | three m a b c ia ib ic =>
    obtain ⟨eq,va,vb,vc⟩ := v
    rcases List.mem_append.mp hm with hab | hc
    · rcases List.mem_append.mp hab with ha | hb
      · exact eq ▸ min_le_of_le_l (ia va ha)
      · exact eq ▸ min_le_of_le_r (min_le_of_le_l (ib vb hb))
    · exact eq ▸ min_le_of_le_r (min_le_of_le_r (ic vc hc))
  | four m a b c d ia ib ic id =>
    obtain ⟨eq,va,vb,vc,vd⟩ := v
    rcases List.mem_append.mp hm with habc | hd
    · rcases List.mem_append.mp habc with hab | hc
      · rcases List.mem_append.mp hab with ha | hb
        · exact eq ▸ min_le_of_le_l (ia va ha)
        · exact eq ▸ min_le_of_le_r (min_le_of_le_l (ib vb hb))
      · exact eq ▸ min_le_of_le_r (min_le_of_le_r (min_le_of_le_l (ic vc hc)))
    · exact eq ▸ min_le_of_le_r (min_le_of_le_r (min_le_of_le_r (id vd hd)))

/-- A leaf handle is a sequence of child indices. -/
abbrev Handle := List Nat

def read : Tree α h → Handle → Option α
  | .leaf x, [] => some x
  | .two _ a _, 0::p | .three _ a .., 0::p | .four _ a .., 0::p => read a p
  | .two _ _ b, 1::p | .three _ _ b _, 1::p | .four _ _ b _ _, 1::p => read b p
  | .three _ _ _ c, 2::p | .four _ _ _ c _, 2::p => read c p
  | .four _ _ _ _ d, 3::p => read d p
  | _, _ => none

def addIndex (i : Nat) (r : Handle × α) : Handle × α := (i :: r.1, r.2)

def minimum [LinearOrder α] : Tree α h → Handle × α
  | .leaf x => ([],x)
  | .two _ a b =>
    if small a ≤ small b then addIndex 0 (minimum a) else addIndex 1 (minimum b)
  | .three _ a b c =>
    if small a ≤ min (small b) (small c) then addIndex 0 (minimum a)
    else if small b ≤ small c then addIndex 1 (minimum b) else addIndex 2 (minimum c)
  | .four _ a b c d =>
    if small a ≤ min (small b) (min (small c) (small d)) then addIndex 0 (minimum a)
    else if small b ≤ min (small c) (small d) then addIndex 1 (minimum b)
    else if small c ≤ small d then addIndex 2 (minimum c) else addIndex 3 (minimum d)

theorem minimum_spec [LinearOrder α] (t : Tree α h) (v : Valid t) :
    read t (minimum t).1 = some (minimum t).2 ∧ (minimum t).2 = small t ∧ (minimum t).1.length = h := by
  induction t with
  | leaf => simp [minimum,small,read]
  | two m a b ia ib =>
    obtain ⟨eq,va,vb⟩ := v
    simp only [minimum]
    split <;> rename_i hh
    · rw [min_eq_left hh] at eq
      simpa [addIndex,read,small,eq] using ia va
    · rw [min_eq_right (le_of_not_ge hh)] at eq
      simpa [addIndex,read,small,eq] using ib vb
  | three m a b c ia ib ic =>
    obtain ⟨eq,va,vb,vc⟩ := v
    simp only [minimum]
    split <;> rename_i ha
    · rw [min_eq_left ha] at eq
      simpa [addIndex,read,small,eq] using ia va
    · split <;> rename_i hb
      · rw [min_eq_right (le_of_not_ge ha), min_eq_left hb] at eq
        simpa [addIndex,read,small,eq] using ib vb
      · rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb)] at eq
        simpa [addIndex,read,small,eq] using ic vc
  | four m a b c d ia ib ic id =>
    obtain ⟨eq,va,vb,vc,vd⟩ := v
    simp only [minimum]
    split <;> rename_i ha
    · rw [min_eq_left ha] at eq
      simpa [addIndex,read,small,eq] using ia va
    · rw [min_eq_right (le_of_not_ge ha)] at eq
      split <;> rename_i hb
      · rw [min_eq_left hb] at eq
        simpa [addIndex,read,small,eq] using ib vb
      · rw [min_eq_right (le_of_not_ge hb)] at eq
        split <;> rename_i hc
        · rw [min_eq_left hc] at eq
          simpa [addIndex,read,small,eq] using ic vc
        · rw [min_eq_right (le_of_not_ge hc)] at eq
          simpa [addIndex,read,small,eq] using id vd

theorem leaf_bound (t : Tree α h) : 2^h ≤ (keys t).length := by
  induction t with
  | leaf => simp [keys]
  | two _ _ _ ia ib => simp only [keys,List.length_append,Nat.pow_succ]; omega
  | three _ _ _ _ ia ib ic => simp only [keys,List.length_append,Nat.pow_succ]; omega
  | four _ _ _ _ _ ia ib ic id => simp only [keys,List.length_append,Nat.pow_succ]; omega

end CLRS.FibHeap.Heap234
