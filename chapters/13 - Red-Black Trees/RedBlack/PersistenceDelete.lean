import RedBlack.Persistence

namespace CLRS.RedBlack.Persistence

structure Extracted (α : Type*) where
  key : α
  residual : Tree α
  copied : ℕ

/-- Only the ancestors on the leftmost path are copied. At its endpoint
the entire right subtree survives unchanged. -/
def popPlain : Tree α → Option (Extracted α)
  | .empty => none
  | .node c l x r =>
    match popPlain l with
    | none => some ⟨x, r, 0⟩
    | some p => some ⟨p.key, .node c p.residual x r, p.copied + 1⟩

theorem plain_none (t : Tree α) : popPlain t = none ↔ t = .empty := by
  cases t with
  | empty => simp [popPlain]
  | node c l x r => cases e : popPlain l <;> simp [popPlain, e]

theorem plain_extract (t : Tree α) (p : Extracted α) (h : popPlain t = some p) :
    inorder t = p.key :: inorder p.residual ∧ p.copied + 1 ≤ height t := by
  induction t generalizing p with
  | empty => contradiction
  | node c l x r il ir =>
    cases e : popPlain l with
    | none =>
      have he := (plain_none l).mp e
      subst l
      simp only [popPlain, Option.some.injEq] at h
      subst p
      simp [inorder, height]
    | some q =>
      simp only [popPlain, e, Option.some.injEq] at h
      subst p
      obtain ⟨he, bound⟩ := il q e
      constructor
      · simp [inorder, he]
      · simp only [height]
        exact Nat.succ_le_succ (bound.trans (le_max_left ..))

/-- The deletion copies the search path and, at a two-child splice, the
leftmost path of the original right subtree. -/
def pathErase [LinearOrder α] (k : α) : Tree α → Tree α × ℕ
  | .empty => (.empty, 0)
  | .node c l x r =>
    if k < x then
      let out := pathErase k l
      (.node c out.1 x r, out.2 + 1)
    else if x < k then
      let out := pathErase k r
      (.node c l x out.1, out.2 + 1)
    else match popPlain r with
      | none => (l, 0)
      | some p => (.node c l p.key p.residual, p.copied + 1)

theorem pathErase_copies [LinearOrder α] (k : α) (t : Tree α) :
    (pathErase k t).2 ≤ height t := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    rw [pathErase]
    split
    · exact Nat.succ_le_succ (il.trans (le_max_left ..))
    · split
      · exact Nat.succ_le_succ (ir.trans (le_max_right ..))
      · cases e : popPlain r with
        | none => exact Nat.zero_le _
        | some q => exact (plain_extract r q e).2.trans ((le_max_right ..).trans (Nat.le_succ _))

theorem pathErase_keys [LinearOrder α] (k : α) (t : Tree α)
    (ord : (inorder t).Pairwise (· < ·)) :
    inorder (pathErase k t).1 = (inorder t).erase k := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    have ol := (List.pairwise_append.mp ord).1
    have or := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
    have allLeft : ∀ a ∈ inorder l, a < x :=
      fun a ha => (List.pairwise_append.mp ord).2.2 a ha x (by simp)
    have allRight := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
    rw [pathErase]
    by_cases h : k < x
    · have nr : k ∉ x :: inorder r := fun hk => by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (lt_irrefl _ h)
        · exact (lt_asymm h (allRight _ hk))
      rw [if_pos h]
      simp only [inorder, il ol, List.erase_append]
      by_cases hl : k ∈ inorder l <;> simp [hl, List.erase_of_not_mem nr, List.erase_of_not_mem]
    · rw [if_neg h]
      have nl : k ∉ inorder l := fun hk => h (allLeft k hk)
      by_cases h' : x < k
      · rw [if_pos h']
        simp [inorder, ir or, List.erase_append, nl, ne_of_lt h', List.erase_cons]
      · have eq : k = x := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        subst k
        rw [if_neg (lt_irrefl x)]
        cases e : popPlain r with
        | none =>
          have he := (plain_none r).mp e
          subst r
          simp [inorder, List.erase_append, nl]
        | some p =>
          have he := (plain_extract r p e).1
          simp [inorder, List.erase_append, nl, he]

theorem pathErase_order [LinearOrder α] (k : α) (t : Tree α)
    (ord : (inorder t).Pairwise (· < ·)) :
    (inorder (pathErase k t).1).Pairwise (· < ·) := by
  rw [pathErase_keys k t ord]
  exact ord.sublist (List.erase_sublist ..)

end CLRS.RedBlack.Persistence
