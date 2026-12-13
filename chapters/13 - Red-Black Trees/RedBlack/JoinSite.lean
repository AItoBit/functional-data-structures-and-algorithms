import RedBlack.Join

namespace CLRS.RedBlack.Join

variable {α : Type*}

def rightSite (target : ℕ) : Tree α → ℕ → Tree α
  | .empty, _ => .empty
  | .node c l x r, n =>
    if c = .black ∧ n = target then .node c l x r
    else rightSite target r (childIndex c n)

def rootKey : Tree α → Option α
  | .empty => none
  | .node _ _ x _ => some x

/-- A black internal node with the specified index. A candidate may be
at the root or anywhere below it. The sentinel has no key. -/
inductive BlackKey (m : ℕ) (k : α) : Tree α → Prop where
  | here : Balanced (.node .black l k r) m → BlackKey m k (.node .black l k r)
  | left : BlackKey m k l → BlackKey m k (.node c l x r)
  | right : BlackKey m k r → BlackKey m k (.node c l x r)

theorem blackKey_positive {t : Tree α} {m : ℕ} {k : α} (h : BlackKey m k t) : 0 < m := by
  induction h with
  | here h => cases h with | black _ _ => omega
  | left _ ih => exact ih
  | right _ ih => exact ih

theorem blackKey_mem {t : Tree α} {m : ℕ} {k : α} (h : BlackKey m k t) : k ∈ inorder t := by
  induction h with
  | here _ => simp [inorder]
  | left _ ih => exact List.mem_append_left _ ih
  | right _ ih => exact List.mem_append_right _ (List.mem_cons_of_mem _ ih)

theorem blackKey_le_index {t : Tree α} {m n : ℕ} {k : α}
    (h : Balanced t n) (cand : BlackKey m k t) : m ≤ n := by
  induction h with
  | empty => cases cand
  | red _ _ _ _ hl hr =>
    cases cand with
    | left h => exact hl h
    | right h => exact hr h
  | black bl br hl hr =>
    cases cand with
    | here h => exact (balanced_unique h (Balanced.black bl br)).le
    | left h => exact (hl h).trans (Nat.le_succ _)
    | right h => exact (hr h).trans (Nat.le_succ _)

theorem rightSite_black {t : Tree α} {n target : ℕ} (h : Balanced t n) (le : target ≤ n) :
    Balanced (rightSite target t n) target ∧ color (rightSite target t n) = .black := by
  induction h with
  | empty =>
    have e : target = 0 := by omega
    subst target
    exact ⟨.empty,rfl⟩
  | red _ _ _ _ _ ih => simpa [rightSite, childIndex] using ih le
  | @black l n r x bl br _ ih =>
    by_cases q : n+1 = target
    · simp [rightSite, q, color]
      exact q ▸ Balanced.black bl br
    · simpa [rightSite, childIndex, q] using ih (by omega)

theorem rightSite_witness {t : Tree α} {n target : ℕ} (h : Balanced t n) (le : target ≤ n)
    (positive : 0 < target) :
    ∃ k, rootKey (rightSite target t n) = some k ∧ BlackKey target k t := by
  induction h with
  | empty => omega
  | @red l n r x bl br cl cr ihl ihr =>
    obtain ⟨k, hk, hc⟩ := ihr le
    exact ⟨k, by simpa [rightSite, childIndex] using hk, .right hc⟩
  | @black l n r x bl br ihl ihr =>
    by_cases q : n+1 = target
    · refine ⟨x, by simp [rightSite, q, rootKey], .here ?_⟩
      exact q ▸ Balanced.black bl br
    · obtain ⟨k, hk, hc⟩ := ihr (by omega)
      exact ⟨k, by simpa [rightSite, childIndex, q] using hk, .right hc⟩

private theorem leftKey_le_rightSite [LinearOrder α] {l r : Tree α} {n target : ℕ} {x k : α}
    (br : Balanced r n) (le : target ≤ n) (ord : (inorder l ++ x :: inorder r).Pairwise (· < ·))
    (lc : BlackKey target k l) :
    ∃ w, rootKey (rightSite target r n) = some w ∧ k ≤ w := by
  obtain ⟨w, hw, hc⟩ := rightSite_witness br le (blackKey_positive lc)
  have cross := (List.pairwise_append.mp ord).2.2
  exact ⟨w,hw,(cross k (blackKey_mem lc) w (List.mem_cons_of_mem _ (blackKey_mem hc))).le⟩

/-- The selected black subtree has the greatest root key among the
black internal nodes at that black-height, whenever such a node exists. -/
theorem rightSite_largest [LinearOrder α] {t : Tree α} {n target : ℕ} {k : α}
    (h : Balanced t n) (le : target ≤ n) (ord : (inorder t).Pairwise (· < ·))
    (cand : BlackKey target k t) :
    ∃ w, rootKey (rightSite target t n) = some w ∧ k ≤ w := by
  induction h with
  | empty => cases cand
  | @red l n r x bl br cl cr ihl ihr =>
    have rr := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
    cases cand with
    | left lc => simpa [rightSite, childIndex] using leftKey_le_rightSite br le ord lc
    | right rc => simpa [rightSite, childIndex] using ihr le rr rc
  | @black l n r x bl br ihl ihr =>
    have rr := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
    by_cases q : n+1 = target
    · cases cand with
      | here hc => exact ⟨_, by simp [rightSite, q, rootKey], le_rfl⟩
      | left hc => have hh := blackKey_le_index bl hc; omega
      | right hc => have hh := blackKey_le_index br hc; omega
    · have hsmall : target ≤ n := by omega
      cases cand with
      | here hc => exact (q (balanced_unique (.black bl br) hc)).elim
      | left lc => simpa [rightSite, childIndex, q] using leftKey_le_rightSite br hsmall ord lc
      | right rc => simpa [rightSite, childIndex, q] using ihr hsmall rr rc

end CLRS.RedBlack.Join
