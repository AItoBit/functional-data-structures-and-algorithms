import Augment.MinGap
import Augment.Insert
import Augment.Erase

namespace CLRS.Augment.MinGap

def cacheSpec : Spec ℤ Summary := ⟨none, fun l x r => combine (combine l (one x)) r⟩

abbrev Store := Tree ℤ Summary

abbrev keys (t : Store) := RedBlack.inorder (forget t)

def Valid (t : Store) := Consistent cacheSpec t ∧ RedBlack.Valid (forget t)

theorem empty_valid : Valid .empty := ⟨trivial, .nil, rfl, ⟨0, .empty⟩⟩

def insertKey (k : ℤ) (t : Store) : Store := insert cacheSpec k t

def deleteKey (k : ℤ) (t : Store) : Store := erase cacheSpec k t

def minGap (t : Store) : WithTop ℤ := answer (summary cacheSpec t)

theorem fold_summarize (t : RedBlack.Tree ℤ) :
    fold cacheSpec t = summarize (RedBlack.inorder t) := by
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    change combine (combine (fold cacheSpec l) (one x)) (fold cacheSpec r) = _
    rw [il, ir]
    simp [RedBlack.inorder, summarize_append, summarize, combine_assoc]

theorem minGap_spec (t : Store) (ht : Valid t) :
    (minGap t = ⊤ ↔ differences (keys t) = []) ∧
    ∀ d : ℤ, minGap t = ↑d ↔
      d ∈ differences (keys t) ∧ ∀ e ∈ differences (keys t), d ≤ e := by
  rw [minGap, summary_fold ht.1, fold_summarize]
  exact answer_exact _ (ht.2.1.imp (fun h => h.le))

theorem insert_spec (k : ℤ) (t : Store) (ht : Valid t) (fresh : k ∉ keys t) :
    Valid (insertKey k t) ∧ (keys (insertKey k t)).Perm (k :: keys t) := by
  have a := insert_refines cacheSpec k t ht.1
  unfold insertKey
  refine ⟨⟨a.1, ?_⟩, ?_⟩
  · rw [a.2]
    exact RedBlack.Insertion.insert_valid k _ ht.2 fresh
  · change (RedBlack.inorder (forget (insert cacheSpec k t))).Perm _
    rw [a.2]
    exact RedBlack.Insertion.insert_perm k _

theorem delete_spec (k : ℤ) (t : Store) (ht : Valid t) :
    Valid (deleteKey k t) ∧ keys (deleteKey k t) = (keys t).erase k := by
  have a := erase_refines cacheSpec k t ht.1
  unfold deleteKey
  refine ⟨⟨a.1, ?_⟩, ?_⟩
  · rw [a.2]
    exact RedBlack.Delete.erase_valid k ht.2
  · change RedBlack.inorder (forget (erase cacheSpec k t)) = _
    rw [a.2]
    exact RedBlack.Delete.erase_keys k (forget t) ht.2.1

def search (k : ℤ) : Store → Bool × ℕ
  | .empty => (false, 0)
  | .node _ l x r _ =>
    if k < x then
      let q := search k l
      (q.1, q.2+1)
    else if x < k then
      let q := search k r
      (q.1, q.2+1)
    else (true, 1)

theorem search_spec (k : ℤ) (t : Store) (hs : (keys t).Pairwise (· < ·)) :
    ((search k t).1 = true ↔ k ∈ keys t) ∧
    (search k t).2 ≤ RedBlack.height (forget t) := by
  induction t with
  | empty => simp [search, keys, forget, RedBlack.inorder, RedBlack.height]
  | node c l x r v il ir =>
    change (keys l ++ x :: keys r).Pairwise (· < ·) at hs
    obtain ⟨left,right,order⟩ := List.pairwise_append.mp hs
    obtain ⟨xr,right⟩ := List.pairwise_cons.mp right
    obtain ⟨lf,lv⟩ := il left
    obtain ⟨rf,rv⟩ := ir right
    rw [search]
    change _ ∧ _ ≤ max (RedBlack.height (forget l)) (RedBlack.height (forget r))+1
    rw [show keys (.node c l x r v) = keys l ++ x :: keys r from rfl, List.mem_append, List.mem_cons]
    split
    · rename_i h
      have n : k ≠ x := ne_of_lt h
      have nr : k ∉ keys r := fun hk => lt_asymm h (xr k hk)
      simp [lf, n, nr]
      exact Or.inl lv
    · rename_i h
      split
      · rename_i ha
        have n : k ≠ x := ne_of_gt ha
        have nl : k ∉ keys l := fun hk => lt_asymm (order k hk x (by simp)) ha
        simp [rf, n, nl]
        exact Or.inr rv
      · rename_i ha
        have eq : k = x := le_antisymm (le_of_not_gt ha) (le_of_not_gt h)
        simp [eq]

theorem logarithmic_visits (k : ℤ) (t : Store) (ht : Valid t) :
    (Insert.run cacheSpec k t).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget t) + 1) ∧
    (Erase.run cacheSpec k t).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget t) + 1) ∧
    (search k t).2 ≤ 2 * Nat.log 2 (RedBlack.size (forget t) + 1) := by
  have ei := congrArg RedBlack.Insertion.Result.visits (Insert.run_spec cacheSpec k t ht.1).2
  have ee := congrArg RedBlack.Delete.Run.visits (Erase.run_spec cacheSpec k t ht.1).2
  exact ⟨ei.trans_le (RedBlack.Insertion.visits_logarithmic k _ ht.2),
    ee.trans_le (RedBlack.Delete.erase_log_visits k ht.2),
    (search_spec k t ht.2.1).2.trans (RedBlack.height_bound ht.2)⟩

theorem gap_example :
    minGap ([1,5,9,15,18,22].foldl (fun t x => insertKey x t) .empty) = ((3 : ℤ) : WithTop ℤ) := by
  decide

end CLRS.Augment.MinGap
