import Augment.Threads
import Augment.Updates
import Augment.OrderStatistics

namespace CLRS.Augment.ThreadedOrderTree
open OrderStatistics

structure State (α : Type*) where
  tree : OTree α
  links : Threads.Store α

variable {α : Type*} [LinearOrder α]

def Valid (s : State α) :=
  CLRS.Augment.Valid sizeSpec s.tree ∧ Threads.Encoding s.links (contents s.tree)

def empty : State α := ⟨.empty, Threads.empty⟩

theorem empty_valid : Valid (empty : State α) :=
  ⟨CLRS.Augment.empty_valid _, Threads.empty_encoding⟩

/-- Distinct-key insertion. The three descents are lower rank, predecessor
selection (omitted at index zero), and successor selection. -/
def insert (k : α) (s : State α) : State α :=
  let i := (lowerRank k s.tree).1
  let p := if i = 0 then none else (select s.tree (i-1)).1
  let q := (select s.tree i).1
  ⟨CLRS.Augment.insert sizeSpec k s.tree, Threads.insert s.links p k q⟩

/-- Deletion is specified for a live node. Its stored links make a separate
predecessor or successor search unnecessary. -/
def erase (k : α) (s : State α) : State α :=
  ⟨CLRS.Augment.erase sizeSpec k s.tree, Threads.erase s.links k⟩

private theorem cut (k : α) (xs : List α) (o : xs.Pairwise (· < ·)) (fresh : k ∉ xs) :
    ∃ pre post, xs = pre ++ post ∧
      (xs.filter fun x => decide (x < k)).length = pre.length ∧
      (∀ a ∈ pre, a < k) ∧ (∀ b ∈ post, k < b) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨s,t⟩ := List.pairwise_cons.mp o
    have kn : k ≠ x := fun e => fresh (e ▸ List.mem_cons_self ..)
    have rest : k ∉ xs := fun h => fresh (List.mem_cons_of_mem _ h)
    by_cases h : x < k
    · obtain ⟨pre,post,E,L,A,B⟩ := ih t rest
      refine ⟨x::pre,post,by simp [E], ?_, ?_, B⟩
      · simp [h,L]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h
        · exact A a ha
    · have h' : k < x := lt_of_le_of_ne (le_of_not_gt h) kn
      have all : ∀ a ∈ x::xs, k < a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h'
        · exact h'.trans (s a ha)
      have F : (List.filter (fun x => decide (x < k)) (x::xs)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [not_lt_of_ge (all a ha).le]
      exact ⟨[],x::xs,rfl,by rw [F],by simp,all⟩

omit [LinearOrder α] in
private theorem pred_index (pre post : List α) :
    (if pre.length = 0 then none else (pre++post)[pre.length-1]?) = pre.getLast? := by
  by_cases z : pre.length = 0
  · have E : pre = [] := List.length_eq_zero_iff.mp z
    subst pre
    rfl
  · rw [if_neg z, List.getElem?_append_left (by omega), List.getLast?_eq_getElem?]

omit [LinearOrder α] in
private theorem succ_index (pre post : List α) :
    (pre++post)[pre.length]? = post.head? := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.head?_eq_getElem?]

theorem insert_valid (k : α) (s : State α) (h : Valid s) (fresh : k ∉ contents s.tree) :
    Valid (insert k s) := by
  have iv := CLRS.Augment.insert_valid sizeSpec k s.tree h.1 fresh
  obtain ⟨pre,post,E,rank,A,B⟩ := cut k _ h.1.2.1 fresh
  have R := (lowerRank_count k s.tree h.1.1 (h.1.2.1.imp (fun e => e.le))).trans rank
  have old : (pre++post).Pairwise (· < ·) := E ▸ h.1.2.1
  obtain ⟨P,Q,X⟩ := List.pairwise_append.mp old
  have O : (pre ++ k::post).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨P,List.pairwise_cons.mpr ⟨B,Q⟩,?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact A a ha
    · exact X a ha b hb
  have perm : (contents (CLRS.Augment.insert sizeSpec k s.tree)).Perm (pre++k::post) := by
    have p := CLRS.Augment.insert_keys sizeSpec k s.tree h.1.1
    rw [E] at p
    exact p.trans List.perm_middle.symm
  have K : contents (CLRS.Augment.insert sizeSpec k s.tree) = pre++k::post :=
    List.Perm.eq_of_sorted (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (iv.2.1.imp (fun e => e.le)) (O.imp (fun e => e.le)) perm
  have nd : (pre++k::post).Nodup := O.imp (fun e => ne_of_lt e)
  refine ⟨iv, ?_⟩
  have oldLinks := Threads.insert_encoding s.links pre post k (E ▸ h.2) nd
  change Threads.Encoding (insert k s).links (contents (CLRS.Augment.insert sizeSpec k s.tree))
  rw [K]
  unfold insert
  simp only [R, select_correct s.tree h.1.1, E, pred_index, succ_index]
  exact oldLinks

omit [LinearOrder α] in
private theorem find_cut (k : α) (xs : List α) (mem : k ∈ xs) :
    ∃ pre post, xs = pre ++ k::post := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with e|m
    · subst a
      exact ⟨[],xs,rfl⟩
    · obtain ⟨pre,post,E⟩ := ih m
      exact ⟨a::pre,post,by simp [E]⟩

theorem erase_valid (k : α) (s : State α) (h : Valid s) (live : k ∈ contents s.tree) :
    Valid (erase k s) := by
  obtain ⟨pre,post,E⟩ := find_cut k _ live
  have oldOrd : (pre++k::post).Pairwise (· < ·) := E ▸ h.1.2.1
  have nd : (pre++k::post).Nodup := oldOrd.imp (fun e => ne_of_lt e)
  have notPre : k ∉ pre := fun H => (List.nodup_append.mp nd).2.2 H (by simp)
  have K : contents (CLRS.Augment.erase sizeSpec k s.tree) = pre++post := by
    change RedBlack.inorder (forget (CLRS.Augment.erase sizeSpec k s.tree)) = _
    rw [CLRS.Augment.erase_keys sizeSpec k s.tree h.1]
    change (contents s.tree).erase k = _
    rw [E, List.erase_append_right _ notPre]
    simp
  refine ⟨CLRS.Augment.erase_valid sizeSpec k s.tree h.1, ?_⟩
  change Threads.Encoding (Threads.erase s.links k) (contents (CLRS.Augment.erase sizeSpec k s.tree))
  rw [K]
  exact Threads.erase_encoding _ _ _ _ (E ▸ h.2) nd

/-- Model visits plus the bounded local cache and link writes. -/
def insertCharge (k : α) (s : State α) :=
  let i := (lowerRank k s.tree).1
  (lowerRank k s.tree).2 + (if i=0 then 0 else (select s.tree (i-1)).2) +
  (select s.tree i).2 + updateAllowance (Insert.run sizeSpec k s.tree).visits + 4

def eraseCharge (k : α) (s : State α) :=
  updateAllowance (Erase.run sizeSpec k s.tree).visits + 2

theorem work (k : α) (s : State α) (h : Valid s) :
    insertCharge k s ≤ 16 * Nat.log 2 (RedBlack.size (forget s.tree)+1) + 9 ∧
    eraseCharge k s ≤ 10 * Nat.log 2 (RedBlack.size (forget s.tree)+1) + 7 := by
  have a := lowerRank_cost k s.tree
  have b := select_cost s.tree ((lowerRank k s.tree).1 - 1)
  have c := select_cost s.tree (lowerRank k s.tree).1
  have D := RedBlack.height_bound h.1.2
  change depth s.tree ≤ _ at D
  obtain ⟨I,E⟩ := update_allowance sizeSpec k s.tree h.1
  have T : (if (lowerRank k s.tree).1 = 0 then 0 else
      (select s.tree ((lowerRank k s.tree).1 - 1)).2) ≤ depth s.tree := by
    split
    · exact Nat.zero_le _
    · exact b
  simp only [insertCharge, eraseCharge]
  constructor <;> omega

end CLRS.Augment.ThreadedOrderTree
