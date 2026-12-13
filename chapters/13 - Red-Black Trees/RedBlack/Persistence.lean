import RedBlack.Insertion
import RedBlack.Delete

namespace CLRS.RedBlack.Persistence

/-- Each return allocates one node along the path and reuses the untouched child. -/
def pathInsert [LT α] [DecidableLT α] (k : α) : Tree α → Tree α × ℕ
  | .empty => (.node .black .empty k .empty, 1)
  | .node c l x r =>
    if k < x then
      let q := pathInsert k l
      (.node c q.1 x r, q.2 + 1)
    else
      let q := pathInsert k r
      (.node c l x q.1, q.2 + 1)

theorem pathInsert_copies [LT α] [DecidableLT α] (k : α) (t : Tree α) :
    (pathInsert k t).2 ≤ height t + 1 := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    rw [pathInsert]
    split
    · exact Nat.succ_le_succ (il.trans (Nat.succ_le_succ (le_max_left ..)))
    · exact Nat.succ_le_succ (ir.trans (Nat.succ_le_succ (le_max_right ..)))

theorem pathInsert_perm [LT α] [DecidableLT α] (k : α) (t : Tree α) :
    (inorder (pathInsert k t).1).Perm (k :: inorder t) := by
  induction t with
  | empty => exact .refl _
  | node c l x r il ir =>
    rw [pathInsert]
    split
    · simpa only [inorder, List.cons_append] using il.append_right (x :: inorder r)
    · simp only [inorder]
      exact ((List.Perm.cons x ir).append_left (inorder l)).trans
        ((List.Perm.swap k x _).append_left (inorder l) |>.trans
          (List.perm_middle))

theorem pathInsert_ordered [LinearOrder α] (k : α) (t : Tree α)
    (ord : (inorder t).Pairwise (· < ·)) (fresh : k ∉ inorder t) :
    (inorder (pathInsert k t).1).Pairwise (· < ·) := by
  induction t with
  | empty => simp [pathInsert, inorder]
  | node c l x r il ir =>
    simp only [inorder, List.pairwise_append, List.pairwise_cons, List.mem_cons,
      List.mem_append, not_or] at ord fresh
    obtain ⟨hl, ⟨hx, hr⟩, cross⟩ := ord
    rw [pathInsert]
    split
    · rename_i h
      simp only [inorder, List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨il hl fresh.1, ⟨hx, hr⟩, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp ((pathInsert_perm k l).mem_iff.mp ha) with rfl | old
      · exact hb.elim (fun e => e ▸ h) (fun hb => h.trans (hx b hb))
      · exact cross a old b hb
    · rename_i h
      have h' : x < k := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm fresh.2.1)
      simp only [inorder, List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨hl, ⟨?_, ir hr fresh.2.2⟩, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ((pathInsert_perm k r).mem_iff.mp ha) with rfl | old
        · exact h'
        · exact hx _ old
      · intro a ha b hb
        rcases hb with rfl | hb
        · exact cross a ha _ (Or.inl rfl)
        rcases List.mem_cons.mp ((pathInsert_perm k r).mem_iff.mp hb) with rfl | old
        · exact (cross a ha x (Or.inl rfl)).trans h'
        · exact cross a ha _ (Or.inr old)

/-- If child links and exact parent links are stored in the shared records,
a copied internal record forces its children to be copied as well. -/
def Copies (copied : α → Prop) : Tree α → Prop
  | .empty => True
  | .node _ l x r => copied x ∧ Copies copied l ∧ Copies copied r

def rootCopied (copied : α → Prop) : Tree α → Prop
  | .empty => True
  | .node _ _ x _ => copied x

def ParentClosure (copied : α → Prop) : Tree α → Prop
  | .empty => True
  | .node _ l x r => (copied x → rootCopied copied l ∧ rootCopied copied r) ∧
      ParentClosure copied l ∧ ParentClosure copied r

theorem parent_copy_all (copied : α → Prop) (t : Tree α) :
    rootCopied copied t → ParentClosure copied t → Copies copied t := by
  induction t with
  | empty => simp [Copies]
  | node c l x r il ir =>
    intro h hc
    exact ⟨h, il (hc.1 h).1 hc.2.1, ir (hc.1 h).2 hc.2.2⟩

theorem count_copies (copied : α → Prop) [DecidablePred copied] (t : Tree α)
    (h : Copies copied t) : ((inorder t).filter fun x => decide (copied x)).length = size t := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    obtain ⟨hx, hl, hr⟩ := h
    simp [inorder, size, List.filter_append, hx, il hl, ir hr]
    omega

/-- Unit charge covers a fixed local repair at every visited node, including
path copying. The final recoloring uses one additional unit. -/
def rbInsertCharge [LinearOrder α] (k : α) (t : Tree α) :=
  (Insertion.raw k t).visits + 1

def rbEraseCharge [LinearOrder α] (k : α) (t : Tree α) :=
  (Delete.run k t).visits + 1

theorem persistent_logarithmic [LinearOrder α] (k : α) (t : Tree α) (h : Valid t) :
    rbInsertCharge k t ≤ 2 * Nat.log 2 (size t + 1) + 2 ∧
    rbEraseCharge k t ≤ 2 * Nat.log 2 (size t + 1) + 2 := by
  have a := Insertion.visits_logarithmic k t h
  have b := Delete.erase_log_visits k h
  unfold rbInsertCharge rbEraseCharge
  omega

end CLRS.RedBlack.Persistence
