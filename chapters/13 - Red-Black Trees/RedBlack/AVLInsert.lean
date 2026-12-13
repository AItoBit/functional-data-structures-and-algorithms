import RedBlack.AVL

namespace CLRS.RedBlack.AVL

structure Result (α : Type*) where
  tree : Tree α
  visits : ℕ
  rotations : ℕ
  deriving Repr

def finish (child : Result α) (a : Tree α × ℕ) : Result α :=
  ⟨a.1, child.visits + 1, child.rotations + a.2⟩

def insert [LinearOrder α] (x : α) : Tree α → Result α
  | .empty => ⟨make .empty x .empty, 1, 0⟩
  | .node l y r h =>
    if x < y then
      let a := insert x l
      finish a (balance a.tree y r)
    else if y < x then
      let a := insert x r
      finish a (balance l y a.tree)
    else ⟨.node l y r h, 1, 0⟩

structure Desc (t : Tree α) (a : Result α) : Prop where
  balanced : Balanced a.tree
  lower : ht t ≤ ht a.tree
  upper : ht a.tree ≤ ht t + 1
  work : a.visits ≤ ht t + 1
  rotations : a.rotations ≤ 2
  grows : ht t < ht a.tree → a.rotations = 0 ∧ (0 < ht t → Unequal a.tree)

theorem finish_left (l r : Tree α) (y : α) (a : Result α)
    (_bl : Balanced l) (br : Balanced r) (lr : ht l ≤ ht r + 1) (rl : ht r ≤ ht l + 1)
    (d : Desc l a) : Desc (make l y r) (finish a (balance a.tree y r)) := by
  have b := d.balanced
  have low := d.lower
  have high := d.upper
  have w := d.work
  have rc := d.rotations
  have grow := d.grows
  by_cases heavy : ht r + 1 < ht a.tree
  · have eq : ht a.tree = ht r + 2 := by omega
    obtain ⟨hb,_,_,hr,_,_,hbht⟩ := left_spec a.tree y r b br eq
    obtain ⟨zero, ne⟩ := grow (by omega)
    have h' := hbht (ne (by omega))
    rw [balance, if_pos heavy]
    refine ⟨hb, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [finish, ht_make]
    · omega
    · omega
    · omega
    · omega
    · intro contradiction
      omega
  · have oh : ¬ ht a.tree + 1 < ht r := by omega
    rw [balance, if_neg heavy, if_neg oh]
    refine ⟨(balanced_make ..).mpr ⟨b, br, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [finish, ht_make]
    · omega
    · omega
    · omega
    · omega
    · intro g
      exact ⟨by have h := (grow (by omega)).1; omega, fun _ => by
        change ht a.tree ≠ ht r
        omega⟩

theorem finish_right (l r : Tree α) (y : α) (a : Result α)
    (bl : Balanced l) (_br : Balanced r) (lr : ht l ≤ ht r + 1) (rl : ht r ≤ ht l + 1)
    (d : Desc r a) : Desc (make l y r) (finish a (balance l y a.tree)) := by
  have b := d.balanced
  have low := d.lower
  have high := d.upper
  have w := d.work
  have rc := d.rotations
  have grow := d.grows
  have oh : ¬ ht a.tree + 1 < ht l := by omega
  by_cases heavy : ht l + 1 < ht a.tree
  · have eq : ht a.tree = ht l + 2 := by omega
    obtain ⟨hb,_,_,hr,_,_,hbht⟩ := right_spec l y a.tree bl b eq
    obtain ⟨zero, ne⟩ := grow (by omega)
    have h' := hbht (ne (by omega))
    rw [balance, if_neg oh, if_pos heavy]
    refine ⟨hb, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [finish, ht_make]
    · omega
    · omega
    · omega
    · omega
    · intro contradiction
      omega
  · rw [balance, if_neg oh, if_neg heavy]
    refine ⟨(balanced_make ..).mpr ⟨bl, b, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [finish, ht_make]
    · omega
    · omega
    · omega
    · omega
    · intro g
      exact ⟨by have h := (grow (by omega)).1; omega, fun _ => by
        change ht l ≠ ht a.tree
        omega⟩

theorem insert_desc [LinearOrder α] (x : α) (t : Tree α) (h : Balanced t) :
    Desc t (insert x t) := by
  induction t with
  | empty =>
    refine ⟨(balanced_make ..).mpr ⟨trivial,trivial, by simp [ht], by simp [ht]⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · change 1 ≤ 1; exact le_rfl
    · change 1 ≤ 1; exact le_rfl
    · exact Nat.zero_le _
    · intro _
      exact ⟨rfl, fun no => (Nat.lt_irrefl 0 no).elim⟩
  | node l y r H il ir =>
    obtain ⟨bl,br,hH,lr,rl⟩ := h
    subst H
    by_cases small : x < y
    · simpa only [insert, if_pos small] using finish_left l r y (insert x l) bl br lr rl (il bl)
    · by_cases large : y < x
      · simpa only [insert, if_neg small, if_pos large] using
          finish_right l r y (insert x r) bl br lr rl (ir br)
      · simp only [insert, if_neg small, if_neg large]
        exact ⟨(balanced_make ..).mpr ⟨bl,br,lr,rl⟩, le_rfl, Nat.le_succ _, by change 1 ≤ _ + 1; omega, Nat.zero_le _,
          fun no => (Nat.lt_irrefl _ no).elim⟩

theorem pairwise_parts [LinearOrder α] (l r : List α) (y : α) :
    (l ++ y :: r).Pairwise (· < ·) ↔
      l.Pairwise (· < ·) ∧ r.Pairwise (· < ·) ∧ (∀ a ∈ l, a < y) ∧ (∀ b ∈ r, y < b) := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons]
  constructor
  · intro ⟨hl, ⟨hx, hr⟩, cross⟩
    exact ⟨hl, hr, fun a ha => cross a ha y (Or.inl rfl), hx⟩
  · intro ⟨hl, hr, hx, hy⟩
    exact ⟨hl, ⟨hy, hr⟩, fun a ha b hb => hb.elim (fun e => e ▸ hx a ha)
      (fun hb => (hx a ha).trans (hy b hb))⟩

set_option maxHeartbeats 1500000 in
theorem insert_content [LinearOrder α] (x : α) (t : Tree α) (h : Valid t) :
    Valid (insert x t).tree ∧ ∀ z, z ∈ keys (insert x t).tree ↔ z = x ∨ z ∈ keys t := by
  induction t with
  | empty => simp [insert, Valid, balanced_make, Balanced, keys, ht]
  | node l y r H il ir =>
    obtain ⟨⟨bl,br,hH,lr,rl⟩, ht⟩ := h
    obtain ⟨sl,sr,kl,kr⟩ := (pairwise_parts (keys l) (keys r) y).mp ht
    by_cases small : x < y
    · simp only [insert, if_pos small, finish]
      have result := insert_desc x l bl
      have low := result.lower
      have high := result.upper
      obtain ⟨⟨bal, sl'⟩, mem⟩ := il ⟨bl,sl⟩
      have hb := balance_spec (insert x l).tree y r bal br (by omega) (by omega)
      refine ⟨⟨hb.1, ?_⟩, ?_⟩
      · rw [hb.2.1, pairwise_parts]
        exact ⟨sl',sr,fun z hz => (mem z).mp hz |>.elim (fun e => e ▸ small) (kl z), kr⟩
      · intro z
        rw [hb.2.1]
        simp only [keys, List.mem_append, List.mem_cons, mem]
        tauto
    · by_cases large : y < x
      · simp only [insert, if_neg small, if_pos large, finish]
        have result := insert_desc x r br
        have low := result.lower
        have high := result.upper
        obtain ⟨⟨bal, sr'⟩, mem⟩ := ir ⟨br,sr⟩
        have hb := balance_spec l y (insert x r).tree bl bal (by omega) (by omega)
        refine ⟨⟨hb.1, ?_⟩, ?_⟩
        · rw [hb.2.1, pairwise_parts]
          exact ⟨sl,sr',kl,fun z hz => (mem z).mp hz |>.elim (fun e => e ▸ large) (kr z)⟩
        · intro z
          rw [hb.2.1]
          simp only [keys, List.mem_append, List.mem_cons, mem]
          tauto
      · have eq : x = y := le_antisymm (le_of_not_gt large) (le_of_not_gt small)
        subst y
        simp only [insert, lt_irrefl, if_false]
        refine ⟨⟨⟨bl,br,hH,lr,rl⟩, ht⟩, ?_⟩
        intro z
        simp only [keys, List.mem_append, List.mem_cons]
        tauto

/-- At most one node needs rebalancing, by at most two elementary rotations.
The visit count includes the newly created leaf. -/
theorem insert_bounds [LinearOrder α] (x : α) (t : Tree α) (h : Balanced t) :
    (insert x t).visits ≤ 2 * Nat.log 2 (size t + 1) + 2 ∧
    (insert x t).rotations ≤ 2 := by
  have desc := insert_desc x t h
  have no := height_bound t h
  exact ⟨by have := desc.work; omega, desc.rotations⟩

def doubleResult : Result ℕ := insert 2 (make (make .empty 1 .empty) 3 .empty)

theorem example_double_rotation :
    keys doubleResult.tree = [1,2,3] ∧ ht doubleResult.tree = 2 ∧ doubleResult.rotations = 2 := by decide

end CLRS.RedBlack.AVL
