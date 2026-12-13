import Mathlib.Data.List.Basic

namespace CLRS.BTrees.Join

/-- A height-indexed 2–3–4 tree. Height counts levels of nodes carrying keys. -/
inductive Tree (α : Type) : Nat → Type where
  | empty : Tree α 0
  | two : Tree α h → α → Tree α h → Tree α (h+1)
  | three : Tree α h → α → Tree α h → α → Tree α h → Tree α (h+1)
  | four : Tree α h → α → Tree α h → α → Tree α h → α → Tree α h → Tree α (h+1)

def keys : Tree α h → List α
  | .empty => []
  | .two a x b => keys a ++ [x] ++ keys b
  | .three a x b y c => keys a ++ [x] ++ keys b ++ [y] ++ keys c
  | .four a x b y c z d => keys a ++ [x] ++ keys b ++ [y] ++ keys c ++ [z] ++ keys d

/-- When a spine update overflows a node, pass a promoted key and its two trees
to the parent. Both resulting subtrees retain the original height. -/
inductive Up (α : Type) (h : Nat) where
  | fit : Tree α h → Up α h
  | promote : Tree α h → α → Tree α h → Up α h

def upKeys : Up α h → List α
  | .fit t => keys t
  | .promote a x b => keys a ++ [x] ++ keys b

def rightJoin (x : α) (r : Tree α h) : (d : Nat) → Tree α (h+d) → Up α (h+d)
  | 0, l => .promote l x r
  | d+1, .two a y b =>
    match rightJoin x r d b with
    | .fit b' => .fit (.two a y b')
    | .promote b' z c => .fit (.three a y b' z c)
  | d+1, .three a y b z c =>
    match rightJoin x r d c with
    | .fit c' => .fit (.three a y b z c')
    | .promote c' w e => .fit (.four a y b z c' w e)
  | d+1, .four a y b z c w e =>
    match rightJoin x r d e with
    | .fit e' => .fit (.four a y b z c w e')
    | .promote e' v f => .promote (.two a y b) z (.three c w e' v f)

def leftJoin (l : Tree α h) (x : α) : (d : Nat) → Tree α (h+d) → Up α (h+d)
  | 0, r => .promote l x r
  | d+1, .two a y b =>
    match leftJoin l x d a with
    | .fit a' => .fit (.two a' y b)
    | .promote c z a' => .fit (.three c z a' y b)
  | d+1, .three a y b z c =>
    match leftJoin l x d a with
    | .fit a' => .fit (.three a' y b z c)
    | .promote e w a' => .fit (.four e w a' y b z c)
  | d+1, .four a y b z c w e =>
    match leftJoin l x d a with
    | .fit a' => .fit (.four a' y b z c w e)
    | .promote f v a' => .promote (.three f v a' y b) z (.two c w e)

theorem rightJoin_keys (x : α) (r : Tree α h) (d : Nat) (l : Tree α (h+d)) :
    upKeys (rightJoin x r d l) = keys l ++ [x] ++ keys r := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases l with
    | two a y b =>
      have q := ih b
      cases hb : rightJoin x r d b <;> simp only [rightJoin, hb, upKeys, keys] at q ⊢ <;>
        simpa only [List.append_assoc] using congrArg (fun tail => (keys a ++ [y]) ++ tail) q
    | three a y b z c =>
      have q := ih c
      cases hc : rightJoin x r d c <;> simp only [rightJoin, hc, upKeys, keys] at q ⊢ <;>
        simpa only [List.append_assoc] using congrArg (fun tail => (keys a ++ [y] ++ keys b ++ [z]) ++ tail) q
    | four a y b z c w e =>
      have q := ih e
      cases he : rightJoin x r d e <;> simp only [rightJoin, he, upKeys, keys] at q ⊢ <;>
        simpa only [List.append_assoc] using congrArg (fun tail => (keys a ++ [y] ++ keys b ++ [z] ++ keys c ++ [w]) ++ tail) q

theorem leftJoin_keys (l : Tree α h) (x : α) (d : Nat) (r : Tree α (h+d)) :
    upKeys (leftJoin l x d r) = keys l ++ [x] ++ keys r := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases r with
    | two a y b =>
      have q := ih a
      cases ha : leftJoin l x d a <;> simp only [leftJoin, ha, upKeys, keys] at q ⊢ <;>
        simpa only [← List.append_assoc] using congrArg (fun head => head ++ ([y] ++ keys b)) q
    | three a y b z c =>
      have q := ih a
      cases ha : leftJoin l x d a <;> simp only [leftJoin, ha, upKeys, keys] at q ⊢ <;>
        simpa only [← List.append_assoc] using congrArg (fun head => head ++ ([y] ++ keys b ++ [z] ++ keys c)) q
    | four a y b z c w e =>
      have q := ih a
      cases ha : leftJoin l x d a <;> simp only [leftJoin, ha, upKeys, keys] at q ⊢ <;>
        simpa only [← List.append_assoc] using congrArg (fun head => head ++ ([y] ++ keys b ++ [z] ++ keys c ++ [w] ++ keys e)) q

def finish : Up α h → (k : Nat) × Tree α k
  | .fit t => ⟨h,t⟩
  | .promote a x b => ⟨h+1,.two a x b⟩

theorem finish_keys (u : Up α h) : keys (finish u).2 = upKeys u := by cases u <;> rfl

theorem finish_height (u : Up α h) : h ≤ (finish u).1 ∧ (finish u).1 ≤ h+1 := by
  cases u <;> simp [finish]

def join (l : Tree α h) (x : α) (r : Tree α k) : (j : Nat) × Tree α j :=
  if le : k ≤ h then
    finish (rightJoin x r (h-k) ((Nat.add_sub_of_le le).symm ▸ l))
  else
    finish (leftJoin l x (k-h) ((Nat.add_sub_of_le (Nat.le_of_not_ge le)).symm ▸ r))

theorem keys_cast (h : k = j) (t : Tree α k) : keys (h ▸ t : Tree α j) = keys t := by
  subst j
  rfl

theorem join_keys (l : Tree α h) (x : α) (r : Tree α k) :
    keys (join l x r).2 = keys l ++ [x] ++ keys r := by
  by_cases hk : k ≤ h
  · unfold join; rw [dif_pos hk, finish_keys, rightJoin_keys, keys_cast]
  · unfold join; rw [dif_neg hk, finish_keys, leftJoin_keys, keys_cast]

theorem join_height (l : Tree α h) (x : α) (r : Tree α k) :
    max h k ≤ (join l x r).1 ∧ (join l x r).1 ≤ max h k + 1 := by
  unfold join
  split <;> rename_i hk
  · simpa [Nat.max_eq_left hk, Nat.add_sub_of_le hk] using
      finish_height (rightJoin x r (h-k) ((Nat.add_sub_of_le hk).symm ▸ l))
  · have le := Nat.le_of_not_ge hk
    simpa [Nat.max_eq_right le, Nat.add_sub_of_le le] using
      finish_height (leftJoin l x (k-h) ((Nat.add_sub_of_le le).symm ▸ r))

theorem join_sorted [LinearOrder α] (l : Tree α h) (x : α) (r : Tree α k)
    (hl : (keys l).Pairwise (· < ·)) (hr : (keys r).Pairwise (· < ·))
    (bl : ∀ a ∈ keys l, a < x) (br : ∀ a ∈ keys r, x < a) :
    (keys (join l x r).2).Pairwise (· < ·) := by
  rw [join_keys]
  simp only [List.pairwise_append, List.pairwise_singleton, and_true, List.mem_singleton, List.mem_append]
  refine ⟨⟨hl, ⟨trivial, ?_⟩⟩, hr, ?_⟩
  · rintro a ha _ rfl
    exact bl a ha
  · rintro a (ha | rfl) b hb
    · exact (bl a ha).trans (br b hb)
    · exact br b hb

end CLRS.BTrees.Join
