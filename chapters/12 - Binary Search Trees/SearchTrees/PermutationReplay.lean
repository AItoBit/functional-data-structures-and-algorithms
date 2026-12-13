import SearchTrees.RandomPermutation
import SearchTrees.RandomHeight
import SearchTrees.QuickCorrespondence

namespace CLRS.SearchTrees.RandomHeight

open QuickCorrespondence

theorem positions_left_mono {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) :
    StrictMono (fun k : Fin i => positions i j (.inl k)) := by
  intro a b h
  change (((slotSet n i j).val.orderIsoOfFin (slot_card _) a).val) <
    (((slotSet n i j).val.orderIsoOfFin (slot_card _) b).val)
  exact ((slotSet n i j).val.orderIsoOfFin (slot_card _)).strictMono h

theorem positions_right_mono {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) :
    StrictMono (fun k : Fin i.rev => positions i j (.inr k)) := by
  intro a b h
  have hc : (slotSet n i j).valᶜ.card = i.rev.val := by
    rw [Finset.card_compl, Fintype.card_fin, slot_card, rev_val]
  change (((slotSet n i j).valᶜ.orderIsoOfFin hc a).val) <
    (((slotSet n i j).valᶜ.orderIsoOfFin hc b).val)
  exact ((slotSet n i j).valᶜ.orderIsoOfFin hc).strictMono h

theorem filter_pos {n m : ℕ} (f : Fin m → Fin n) (mono : StrictMono f)
    (P : Fin n → Bool) (rangeEq : ∀ k, P k = true ↔ ∃ a, f a = k) :
    (List.ofFn (fun k : Fin n => k)).filter P = List.ofFn f := by
  apply List.Sorted.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_ofFn.mpr (fun _ _ h => h)).sublist List.filter_sublist
  · exact List.pairwise_ofFn.mpr mono
  · intro k
    simp [List.mem_ofFn, rangeEq]

def leftKey {n : ℕ} (i : Fin (n+1)) (a : Fin i) : Fin (n+1) :=
  Fin.castLT a (a.isLt.trans i.isLt)

def rightKey {n : ℕ} (i : Fin (n+1)) (b : Fin i.rev) : Fin (n+1) :=
  ⟨i.val + 1 + b.val, by have h := b.isLt; have e := rev_val n i; omega⟩

theorem succAbove_ranks_left {n : ℕ} (i : Fin (n+1)) (a : Fin i) :
    i.succAbove (ranks i (.inl a)) = leftKey i a := by
  have h : (ranks i (.inl a)).castSucc < i := by
    change (ranks i (.inl a)).val < i.val
    rw [ranks_left]
    exact a.isLt
  rw [Fin.succAbove_of_castSucc_lt _ _ h]
  apply Fin.ext
  exact ranks_left i a

theorem succAbove_ranks_right {n : ℕ} (i : Fin (n+1)) (b : Fin i.rev) :
    i.succAbove (ranks i (.inr b)) = rightKey i b := by
  have h : i ≤ (ranks i (.inr b)).castSucc := by
    change i.val ≤ (ranks i (.inr b)).val
    rw [ranks_right]
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  apply Fin.ext
  change (ranks i (.inr b)).val + 1 = i.val + 1 + b.val
  rw [ranks_right]
  omega

theorem key_filter_left {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) (p q) :
    below i (List.ofFn fun k : Fin n => i.succAbove (restPerm i j p q k)) =
      (List.ofFn p).map (leftKey i) := by
  let f (k : Fin n) := i.succAbove (restPerm i j p q k)
  let s := (slotSet n i j).val
  have eq (k : Fin n) : f k < i ↔ k ∈ s := by
    rw [Fin.succAbove_lt_iff_castSucc_lt]
    exact restPerm_slot i j p q k
  have E : ∀ k, decide (k ∈ s) = true ↔ ∃ a, positions i j (.inl a) = k := by
    intro k
    obtain ⟨a,rfl⟩ := (positions i j).surjective k
    cases a with
    | inl a => exact iff_of_true (decide_eq_true (positions_left i j a)) ⟨a,rfl⟩
    | inr b => exact iff_of_false (by simpa only [decide_eq_true_eq] using positions_right i j b) (by rintro ⟨a,h⟩; simpa using (positions i j).injective h)
  have filterEq := filter_pos _ (positions_left_mono i j) _ E
  have el (a : Fin i) : f (positions i j (.inl a)) = leftKey i (p a) := by
    have H : restPerm i j p q (positions i j (.inl a)) = ranks i (.inl (p a)) := by
      simp only [restPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    exact (congrArg i.succAbove H).trans (succAbove_ranks_left i (p a))
  change (List.ofFn f).filter _ = _
  have ef : List.ofFn f = (List.ofFn (fun k : Fin n => k)).map f :=
    (List.map_ofFn (fun k : Fin n => k) f).symm
  rw [ef, List.filter_map]
  simp_rw [Function.comp_def, eq]
  rw [filterEq, List.map_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext el)

theorem key_filter_right {n : ℕ} (i : Fin (n+1)) (j : Fin (n.choose i)) (p q) :
    above i (List.ofFn fun k : Fin n => i.succAbove (restPerm i j p q k)) =
      (List.ofFn q).map (rightKey i) := by
  let f (k : Fin n) := i.succAbove (restPerm i j p q k)
  let s := (slotSet n i j).val
  have eq (k : Fin n) : f k < i ↔ k ∈ s := by
    rw [Fin.succAbove_lt_iff_castSucc_lt]
    exact restPerm_slot i j p q k
  have E : ∀ k, (!decide (k ∈ s)) = true ↔ ∃ a, positions i j (.inr a) = k := by
    intro k
    obtain ⟨a,rfl⟩ := (positions i j).surjective k
    cases a with
    | inl a =>
      have h : positions i j (.inl a) ∈ s := positions_left i j a
      exact iff_of_false (by change (!decide (positions i j (.inl a) ∈ s)) ≠ true; rw [decide_eq_true h]; decide) (by rintro ⟨b,h⟩; simpa using (positions i j).injective h)
    | inr b =>
      have h : positions i j (.inr b) ∉ s := positions_right i j b
      exact iff_of_true (by rw [decide_eq_false h]; decide) ⟨b,rfl⟩
  have filterEq := filter_pos _ (positions_right_mono i j) _ E
  have er (b : Fin i.rev) : f (positions i j (.inr b)) = rightKey i (q b) := by
    have H : restPerm i j p q (positions i j (.inr b)) = ranks i (.inr (q b)) := by
      simp only [restPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    exact (congrArg i.succAbove H).trans (succAbove_ranks_right i (q b))
  change (List.ofFn f).filter _ = _
  have ef : List.ofFn f = (List.ofFn (fun k : Fin n => k)).map f :=
    (List.map_ofFn (fun k : Fin n => k) f).symm
  rw [ef, List.filter_map]
  simp_rw [Function.comp_def, eq]
  rw [filterEq, List.map_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext er)

def relabel (f : α → β) : Tree α → Tree β
  | .empty => .empty
  | .node l x r => .node (relabel f l) (f x) (relabel f r)

theorem relabel_height (f : α → β) (t : Tree α) :
    height (relabel f t) = height t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [relabel, height, hl, hr]

variable [LinearOrder α] [LinearOrder β]

theorem relabel_insert (f : α → β) (m : StrictMono f) (t : Tree α) (a : α) :
    (insert (f a) (relabel f t)).1 = relabel f (insert a t).1 := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    simp only [relabel, QuickCorrespondence.insert, m.lt_iff_lt]
    split <;> simp [hl, hr, relabel]

theorem relabel_run (f : α → β) (m : StrictMono f) (t : Tree α) (xs : List α) :
    (run (relabel f t) (xs.map f)).1 = relabel f (run t xs).1 := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, run, relabel_insert f m, ih]

theorem run_empty_relabel_height (f : α → β) (m : StrictMono f) (xs : List α) :
    height (run .empty (xs.map f)).1 = height (run .empty xs).1 := by
  simpa only [relabel, relabel_height] using
    congrArg height (relabel_run f m .empty xs)

/-- Replay the sequence represented by a code with ordinary chronological BST
insertion. Its structural height equals the recursively encoded height. -/
theorem decode_height (n : ℕ) (u : Code n) :
    height (run .empty (List.ofFn (decode n u))).1 = levels n u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [levels]; rfl
    | succ n =>
      rw [← (Code.step n).symm_apply_apply u]
      generalize Code.step n u = v
      obtain ⟨i,j,l,r⟩ := v
      rw [levels_step, decode_step, List.ofFn_succ]
      simp only [withRoot_zero, withRoot_succ]
      rw [run]
      change height (run (.node .empty i .empty) _).1 = _
      rw [(run_node .empty i .empty _).1, height,
        key_filter_left i j, key_filter_right i j]
      rw [run_empty_relabel_height (leftKey i) (fun _ _ h => h),
        run_empty_relabel_height (rightKey i) (fun a b h => show i.val + 1 + a.val < i.val + 1 + b.val by omega),
        ih i i.isLt l, ih i.rev i.rev.isLt r, Nat.add_comm]

end CLRS.SearchTrees.RandomHeight
