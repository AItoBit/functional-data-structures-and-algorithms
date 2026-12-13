import Augment.OrderExamples

namespace CLRS.RedBlack
variable {α : Type*} [LinearOrder α]

private theorem split_le {l r : List α} {x : α}
    (h : (l ++ x :: r).Pairwise (· ≤ ·)) :
    l.Pairwise (· ≤ ·) ∧ r.Pairwise (· ≤ ·) ∧ (∀ y ∈ l, y ≤ x) ∧ (∀ y ∈ r, x ≤ y) := by
  obtain ⟨hl, hr, cross⟩ := List.pairwise_append.mp h
  obtain ⟨hxr, hr⟩ := List.pairwise_cons.mp hr
  exact ⟨hl, hr, fun y hy => cross y hy x (by simp), hxr⟩

private theorem join_le {l r : List α} {x : α}
    (hl : l.Pairwise (· ≤ ·)) (hr : r.Pairwise (· ≤ ·))
    (hxl : ∀ y ∈ l, y ≤ x) (hxr : ∀ y ∈ r, x ≤ y) :
    (l ++ x :: r).Pairwise (· ≤ ·) := by
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨hxr,hr⟩, ?_⟩
  intro y hy z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxl y hy
  · exact (hxl y hy).trans (hxr z hz)

theorem Insertion.raw_nondecreasing (k : α) (t : Tree α)
    (ht : (inorder t).Pairwise (· ≤ ·)) :
    (inorder (raw k t).tree).Pairwise (· ≤ ·) := by
  induction t with
  | empty => simp [raw, inorder]
  | node c l x r ihl ihr =>
    obtain ⟨pl, pr, hl, hr⟩ := split_le ht
    by_cases q : k < x
    · have hnew : ∀ y ∈ inorder (raw k l).tree, y ≤ x := by
        intro y hy
        rcases List.mem_cons.mp ((raw_perm k l).mem_iff.mp hy) with rfl | old
        · exact q.le
        · exact hl y old
      have h := join_le (ihl pl) pr hnew hr
      cases c <;> simpa [raw, q, inorder, inorder_repairLeft] using h
    · have hnew : ∀ y ∈ inorder (raw k r).tree, x ≤ y := by
        intro y hy
        rcases List.mem_cons.mp ((raw_perm k r).mem_iff.mp hy) with rfl | old
        · exact le_of_not_gt q
        · exact hr y old
      have h := join_le pl (ihr pr) hl hnew
      cases c <;> simpa [raw, q, inorder, inorder_repairRight] using h

/-- Deleting the equal key from a nondecreasing left list and deleting the
equal root have the same key-list effect. All equal keys form one block. -/
private theorem erase_boundary (k : α) (l r : List α)
    (hl : l.Pairwise (· ≤ ·)) (bound : ∀ a ∈ l, a ≤ k) :
    (l ++ k :: r).erase k = l ++ r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    have sub : ∀ x ∈ l, x ≤ k := fun x hx => bound x (List.mem_cons_of_mem _ hx)
    by_cases e : a = k
    · subst a
      simp only [List.cons_append, List.erase_cons_head, List.cons.injEq]
      have move : ∀ s : List α, (∀ a ∈ s, a = k) → s ++ k :: r = k :: (s ++ r) := by
        intro s hs
        induction s with
        | nil => rfl
        | cons a s is =>
          have e := hs a List.mem_cons_self
          have j := is (fun x hx => hs x (List.mem_cons_of_mem _ hx))
          simp [e, j]
      exact move l (fun x hx => le_antisymm (sub x hx) (ha x hx))
    · rw [List.cons_append, List.erase_cons_tail (by simpa using e), ih hl sub, List.cons_append]

theorem Delete.run_keys_nondecreasing (k : α) (t : Tree α)
    (sorted : (inorder t).Pairwise (· ≤ ·)) :
    inorder (run k t).residual.tree = (inorder t).erase k := by
  induction t with
  | empty => simp [run, inorder]
  | node c l x r ihl ihr =>
    simp only [inorder] at sorted ⊢
    obtain ⟨hl, hr, lx, xr⟩ := split_le sorted
    rw [run.eq_def]
    dsimp only
    by_cases small : k < x
    · simp only [if_pos small, liftL_keys, ihl hl]
      have hnr : k ∉ x :: inorder r := by
        intro hk
        rcases List.mem_cons.mp hk with he | hm
        · subst k; exact lt_irrefl x small
        · exact (not_le_of_gt small) (xr _ hm)
      rw [List.erase_append]
      split
      · rfl
      · rename_i hnl
        simp [List.erase_of_not_mem hnl, List.erase_of_not_mem hnr]
    · rw [if_neg small]
      by_cases large : x < k
      · have hnl : k ∉ inorder l := fun hk => (not_le_of_gt large) (lx k hk)
        rw [List.erase_append_right _ hnl]
        simp only [if_pos large, liftR_keys, ihr hr]
        rw [List.erase_cons_tail (by simpa using large.ne)]
      · rw [if_neg large]
        have e : k = x := le_antisymm (le_of_not_gt large) (le_of_not_gt small)
        subst k
        rw [erase_boundary x (inorder l) (inorder r) hl lx]
        cases l with
        | empty => simp [inorder]
        | node lc ll lx lr =>
          cases hm : popMin r with
          | none =>
            have he := popMin_empty.mp hm
            subst r
            simp [hm, inorder]
          | some u =>
            dsimp only
            rw [liftR_keys, (popMin_keys hm).1]

end CLRS.RedBlack

namespace CLRS.Augment.OrderStatistics

variable {α : Type*} [LinearOrder α]

/-- A nondecreasing inorder sequence is enough for positional selection. -/
def WeakValid (t : OTree α) : Prop :=
  (contents t).Pairwise (· ≤ ·) ∧ color t = .black ∧
    ∃ n, CLRS.RedBlack.Balanced (forget t) n

theorem weak_insert_order (k : α) (t : OTree α)
    (hc : Sound t) (ht : WeakValid t) :
    Sound (insert sizeSpec k t) ∧ WeakValid (insert sizeSpec k t) ∧
      (contents (insert sizeSpec k t)).Perm (k :: contents t) := by
  obtain ⟨ok, eq⟩ := insert_refines sizeSpec k t hc
  obtain ⟨sorted, _, n, hb⟩ := ht
  refine ⟨ok, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold contents
    rw [eq, CLRS.RedBlack.Insertion.insert, CLRS.RedBlack.Insertion.inorder_setBlack]
    exact CLRS.RedBlack.Insertion.raw_nondecreasing k (forget t) sorted
  · rw [← forget_color, eq, CLRS.RedBlack.Insertion.insert]
    exact CLRS.RedBlack.Insertion.paint _
  · rw [eq]
    exact CLRS.RedBlack.Insertion.insert_balanced k hb
  · unfold contents
    rw [eq]
    exact CLRS.RedBlack.Insertion.insert_perm k (forget t)

theorem weak_erase_order (k : α) (t : OTree α)
    (hc : Sound t) (ht : WeakValid t) :
    Sound (erase sizeSpec k t) ∧ WeakValid (erase sizeSpec k t) ∧
      contents (erase sizeSpec k t) = (contents t).erase k := by
  obtain ⟨ok, eq⟩ := erase_refines sizeSpec k t hc
  obtain ⟨sorted, black, n, hb⟩ := ht
  have keys : contents (erase sizeSpec k t) = (contents t).erase k := by
    unfold contents
    rw [eq, CLRS.RedBlack.Delete.erase, CLRS.RedBlack.Delete.blacken_inorder]
    exact CLRS.RedBlack.Delete.run_keys_nondecreasing k (forget t) sorted
  obtain ⟨⟨m, hm, _⟩, hbc, _⟩ := CLRS.RedBlack.Delete.run_spec k hb
  refine ⟨ok, ⟨?_, ?_, ?_⟩, keys⟩
  · rw [keys]
    exact sorted.sublist List.erase_sublist
  · rw [← forget_color, eq, CLRS.RedBlack.Delete.erase]
    exact CLRS.RedBlack.Delete.blacken_color _
  · rw [eq, CLRS.RedBlack.Delete.erase]
    exact ⟨m, CLRS.RedBlack.Delete.blacken_black hm (hbc ((forget_color t).trans black))⟩

theorem weak_depth_logarithmic (t : OTree α) (hc : Sound t) (hv : WeakValid t) :
    depth t ≤ 2 * Nat.log 2 (cachedSize t + 1) := by
  obtain ⟨_, hb, n, hbal⟩ := hv
  have bounds := CLRS.RedBlack.height_black_bound hbal
  rw [forget_color, hb] at bounds
  change depth t ≤ 2 * n at bounds
  have lower := CLRS.RedBlack.min_size hbal
  rw [← CLRS.RedBlack.size_inorder, ← size_length t hc] at lower
  exact bounds.trans (Nat.mul_le_mul_left _ (Nat.le_log_of_pow_le (by decide : 1 < 2) lower))

theorem weak_select_logarithmic (t : OTree α) (i : ℕ) (hc : Sound t) (hv : WeakValid t) :
    (osSelectIter t i).2 ≤ 2 * Nat.log 2 (cachedSize t + 1) :=
  (osSelectIter_cost t hc i).trans (weak_depth_logarithmic t hc hv)

end CLRS.Augment.OrderStatistics
