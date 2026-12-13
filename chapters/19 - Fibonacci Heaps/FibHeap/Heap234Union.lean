import FibHeap.Heap234

namespace CLRS.FibHeap.Heap234

abbrev Packed (α : Type) := (h : Nat) × Tree α h
abbrev Heap (α : Type) := Option (Packed α)

inductive Up (α : Type) (h : Nat) where
  | fit : Tree α h → Up α h
  | pair : Tree α h → Tree α h → Up α h

def upKeys : Up α h → List α
  | .fit t => keys t
  | .pair a b => keys a ++ keys b

def UpValid [LinearOrder α] : Up α h → Prop
  | .fit t => Valid t
  | .pair a b => Valid a ∧ Valid b

/-- Splice the shorter heap into the left spine of the taller heap. -/
def splice [LinearOrder α] (l : Tree α h) : (d : Nat) → Tree α (h+d) → Up α (h+d)
  | 0, r => .pair l r
  | d+1, .two _ a b =>
    match splice l d a with
    | .fit a' => .fit (two a' b)
    | .pair p q => .fit (three p q b)
  | d+1, .three _ a b c =>
    match splice l d a with
    | .fit a' => .fit (three a' b c)
    | .pair p q => .fit (four p q b c)
  | d+1, .four _ a b c e =>
    match splice l d a with
    | .fit a' => .fit (four a' b c e)
    | .pair p q => .pair (two p q) (three b c e)

theorem splice_keys [LinearOrder α] (l : Tree α h) (d : Nat) (r : Tree α (h+d)) :
    upKeys (splice l d r) = keys l ++ keys r := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases r with
    | two _ a b =>
      have q := ih a
      cases ha : splice l d a <;> simp only [splice,ha,upKeys,keys_two,keys_three,keys] at q ⊢ <;>
        simpa only [← List.append_assoc] using congrArg (fun pre => pre ++ keys b) q
    | three _ a b c =>
      have q := ih a
      cases ha : splice l d a <;> simp only [splice,ha,upKeys,keys_three,keys_four,keys] at q ⊢ <;>
        simpa only [← List.append_assoc] using congrArg (fun pre => pre ++ keys b ++ keys c) q
    | four _ a b c e =>
      have q := ih a
      cases ha : splice l d a <;> simp only [splice,ha,upKeys,keys_two,keys_three,keys_four,keys] at q ⊢ <;>
        simpa only [← List.append_assoc] using congrArg (fun pre => pre ++ keys b ++ keys c ++ keys e) q

theorem splice_valid [LinearOrder α] (l : Tree α h) (d : Nat) (r : Tree α (h+d))
    (hl : Valid l) (hr : Valid r) : UpValid (splice l d r) := by
  induction d with
  | zero => exact ⟨hl,hr⟩
  | succ d ih =>
    cases r with
    | two _ a b =>
      obtain ⟨_,va,vb⟩ := hr
      have q := ih a va
      cases ha : splice l d a <;> simp [splice,ha,UpValid] at q ⊢
      · exact ⟨q,vb⟩
      · exact ⟨q.1,q.2,vb⟩
    | three _ a b c =>
      obtain ⟨_,va,vb,vc⟩ := hr
      have q := ih a va
      cases ha : splice l d a <;> simp [splice,ha,UpValid] at q ⊢
      · exact ⟨q,vb,vc⟩
      · exact ⟨q.1,q.2,vb,vc⟩
    | four _ a b c e =>
      obtain ⟨_,va,vb,vc,ve⟩ := hr
      have q := ih a va
      cases ha : splice l d a <;> simp [splice,ha,UpValid] at q ⊢
      · exact ⟨q,vb,vc,ve⟩
      · exact ⟨q, vb,vc,ve⟩

def finish [LinearOrder α] : Up α h → Packed α
  | .fit t => ⟨h,t⟩
  | .pair a b => ⟨h+1,two a b⟩

theorem finish_keys [LinearOrder α] (u : Up α h) : keys (finish u).2 = upKeys u := by
  cases u <;> rfl

theorem finish_valid [LinearOrder α] (u : Up α h) (hu : UpValid u) : Valid (finish u).2 := by
  cases u <;> simpa [finish,UpValid] using hu

def meldPacked [LinearOrder α] (l r : Packed α) : Packed α :=
  if le : l.1 ≤ r.1 then
    finish (splice l.2 (r.1-l.1) ((Nat.add_sub_of_le le).symm ▸ r.2))
  else
    finish (splice r.2 (l.1-r.1) ((Nat.add_sub_of_le (Nat.le_of_not_ge le)).symm ▸ l.2))

theorem keys_cast (e : h = k) (t : Tree α h) : keys (e ▸ t : Tree α k) = keys t := by subst k; rfl

theorem valid_cast [LinearOrder α] (e : h = k) (t : Tree α h) : Valid (e ▸ t : Tree α k) ↔ Valid t := by
  subst k
  rfl

theorem meldPacked_keys [LinearOrder α] (l r : Packed α) :
    (keys (meldPacked l r).2).Perm (keys l.2 ++ keys r.2) := by
  unfold meldPacked
  by_cases le : l.1 ≤ r.1
  · rw [dif_pos le, finish_keys, splice_keys, keys_cast]
  · rw [dif_neg le, finish_keys, splice_keys, keys_cast]
    exact List.perm_append_comm

theorem meldPacked_valid [LinearOrder α] (l r : Packed α) (hl : Valid l.2) (hr : Valid r.2) :
    Valid (meldPacked l r).2 := by
  unfold meldPacked
  by_cases le : l.1 ≤ r.1
  · rw [dif_pos le]
    exact finish_valid _ (splice_valid _ _ _ hl ((valid_cast _ _).mpr hr))
  · rw [dif_neg le]
    exact finish_valid _ (splice_valid _ _ _ hr ((valid_cast _ _).mpr hl))

def heapKeys : Heap α → List α
  | none => []
  | some p => keys p.2

def HeapValid [LinearOrder α] : Heap α → Prop
  | none => True
  | some t => Valid t.2

def meld [LinearOrder α] (l r : Heap α) : Heap α :=
  match l,r with
  | none,r => r
  | l,none => l
  | some l,some r => some (meldPacked l r)

theorem meld_keys [LinearOrder α] (l r : Heap α) :
    (heapKeys (meld l r)).Perm (heapKeys l ++ heapKeys r) := by
  cases l <;> cases r <;> simp [meld,heapKeys]
  apply meldPacked_keys

theorem meld_valid [LinearOrder α] (l r : Heap α) (hl : HeapValid l) (hr : HeapValid r) :
    HeapValid (meld l r) := by
  cases l <;> cases r <;> simp only [meld,HeapValid] at hl hr ⊢
  · exact hr
  · exact hl
  · exact meldPacked_valid _ _ hl hr

def insert [LinearOrder α] (k : α) (t : Heap α) : Heap α := meld (some ⟨0,.leaf k⟩) t

theorem insert_keys [LinearOrder α] (k : α) (t : Heap α) :
    (heapKeys (insert k t)).Perm (k :: heapKeys t) := meld_keys _ _

theorem insert_valid [LinearOrder α] (k : α) (t : Heap α) (ht : HeapValid t) :
    HeapValid (insert k t) := meld_valid _ _ trivial ht

def spineVisits : (d : Nat) → Tree α (h+d) → Nat
  | 0, _ => 1
  | d+1, .two _ a _ | d+1, .three _ a .. | d+1, .four _ a .. => 1+spineVisits d a

theorem spineVisits_eq (d : Nat) (t : Tree α (h+d)) : spineVisits d t = 1+d := by
  induction d with
  | zero => rfl
  | succ d ih => cases t <;> simp only [spineVisits,ih] <;> omega

end CLRS.FibHeap.Heap234
