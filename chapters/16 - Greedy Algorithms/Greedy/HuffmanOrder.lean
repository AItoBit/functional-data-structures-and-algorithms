import Greedy.HuffmanCodes

namespace CLRS.Greedy.Huffman

inductive LeafAt : Tree → List Bool → ℕ → Prop where
  | here (a : ℕ) : LeafAt (.leaf a) [] a
  | left {l r p a} : LeafAt l p a → LeafAt (.fork l r) (false::p) a
  | right {l r p a} : LeafAt r p a → LeafAt (.fork l r) (true::p) a

def paint (b : ℕ) : Tree → List Bool → Tree
  | .leaf _, [] => .leaf b
  | .fork l r, false::p => .fork (paint b l p) r
  | .fork l r, true::p => .fork l (paint b r p)
  | t, _ => t

theorem leafAt_paint {t : Tree} {p q : List Bool} {a : ℕ} (h : LeafAt t p a)
    (b : ℕ) (ne : p ≠ q) {c : ℕ} (z : LeafAt t q c) : LeafAt (paint b t p) q c := by
  induction h generalizing q c with
  | here a => cases z; contradiction
  | left h ih =>
    cases z with
    | left hp => exact .left (ih (fun e => ne (by simp [e])) hp)
    | right hp => exact .right hp
  | right h ih =>
    cases z with
    | left hp => exact .left hp
    | right hp => exact .right (ih (fun e => ne (by simp [e])) hp)

theorem paint_cost {t : Tree} {p : List Bool} {a : ℕ} (h : LeafAt t p a) (b : ℕ) :
    (a :: leaves (paint b t p)).Perm (b :: leaves t) ∧
      weight (paint b t p) + a = weight t + b ∧
      cost (paint b t p) + a*p.length = cost t + b*p.length := by
  induction h with
  | here a => exact ⟨.swap ..,Nat.add_comm ..,by simp [paint,cost]⟩
  | left h ih =>
    obtain ⟨p,e,c⟩ := ih
    refine ⟨?_,?_,?_⟩
    · simpa [paint,leaves,List.cons_append] using p.append_right _
    · simp only [paint,weight]; omega
    · simp only [paint,cost,List.length_cons,Nat.mul_succ]; omega
  | right h ih =>
    obtain ⟨p,e,c⟩ := ih
    refine ⟨?_,?_,?_⟩
    · simp only [paint,leaves]
      exact List.perm_middle.symm.trans ((p.append_left _).trans List.perm_middle)
    · simp only [paint,weight]; omega
    · simp only [paint,cost,List.length_cons,Nat.mul_succ]; omega

/-- A heavier symbol never needs a longer codeword than a lighter one.
Equal-frequency symbols may exchange labels without changing cost. -/
theorem optimal_depth_order {t : Tree} (optimal : ∀ u, (leaves u).Perm (leaves t) → cost t ≤ cost u)
    {p q : List Bool} {a b : ℕ} (h : LeafAt t p a) (j : LeafAt t q b) (heavy : b < a) :
    p.length ≤ q.length := by
  by_contra! depthInversion
  have ne : p ≠ q := fun eq => by rw [eq] at depthInversion; omega
  let t1 := paint b t p
  let t2 := paint a t1 q
  obtain ⟨hp,_,hc⟩ := paint_cost h b
  obtain ⟨hq,_,hd⟩ := paint_cost (leafAt_paint h b ne j) a
  have shape := List.Perm.cons_inv (hq.trans hp)
  have no := optimal t2 shape
  have low : (a-b)*(p.length-q.length) > 0 := by
    exact Nat.mul_pos (by omega) (by omega)
  have aa := Nat.sub_add_cancel (Nat.le_of_lt heavy)
  have qq := Nat.sub_add_cancel (Nat.le_of_lt depthInversion)
  change cost t ≤ cost t2 at no
  change cost t1 + a*p.length = cost t + b*p.length at hc
  change cost t2 + b*q.length = cost t1 + a*q.length at hd
  nlinarith only [no,hc,hd,low,aa,qq,
    Nat.add_mul (a-b) b q.length, Nat.add_mul (a-b) b p.length,
    Nat.mul_add (a-b) (p.length-q.length) q.length]

theorem optimal_equal_swap {t : Tree} {p q : List Bool} {a : ℕ} (h : LeafAt t p a)
    (j : LeafAt t q a) (ne : p ≠ q) : cost (paint a (paint a t p) q) = cost t := by
  have e := (paint_cost h a).2.2
  have f := (paint_cost (leafAt_paint h a ne j) a).2.2
  omega

theorem words_leaf {t : Tree} {p : List Bool} {a : ℕ} (h : (p,a) ∈ words t) : LeafAt t p a := by
  induction t generalizing p a with
  | leaf w =>
    have e : (p,a) = ([],w) := by simpa [words] using h
    cases e
    exact .here _
  | fork l r il ir =>
    rw [words,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨⟨q,b⟩,hm,e⟩ := List.mem_map.mp h
      cases e
      exact .left (il hm)
    · obtain ⟨⟨q,b⟩,hm,e⟩ := List.mem_map.mp h
      cases e
      exact .right (ir hm)

abbrev Word := List Bool × ℕ

def ByPriority (a b : Word) : Prop :=
  b.2 < a.2 ∨ b.2 = a.2 ∧ a.1.length ≤ b.1.length

instance : DecidableRel ByPriority := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def orderedWords (t : Tree) :=
  (words t).mergeSort (fun a b => decide (ByPriority a b))

theorem orderedWords_perm (t : Tree) : (orderedWords t).Perm (words t) :=
  List.mergeSort_perm _ _

theorem orderedWords_sorted (t : Tree) : (orderedWords t).Pairwise ByPriority := by
  unfold orderedWords
  simpa using List.sorted_mergeSort
    (le := fun (a b : Word) => decide (ByPriority a b))
    (fun a b c e f => by
      have ab : ByPriority a b := of_decide_eq_true e
      have bc : ByPriority b c := of_decide_eq_true f
      apply decide_eq_true
      unfold ByPriority at *
      omega)
    (fun a b => by
      have : ByPriority a b ∨ ByPriority b a := by unfold ByPriority; omega
      simpa using this) (words t)

theorem ordered_depths {t : Tree} (optimal : ∀ u, (leaves u).Perm (leaves t) → cost t ≤ cost u) :
    (orderedWords t).Pairwise (fun a b => b.2 ≤ a.2 ∧ a.1.length ≤ b.1.length) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have h := List.pairwise_iff_getElem.mp (orderedWords_sorted t) i j hi hj ij
  set a := (orderedWords t)[i]
  set b := (orderedWords t)[j]
  have ha : a ∈ words t := (orderedWords_perm t).mem_iff.mp (List.getElem_mem hi)
  have hb : b ∈ words t := (orderedWords_perm t).mem_iff.mp (List.getElem_mem hj)
  rcases a with ⟨p,a⟩
  rcases b with ⟨q,b⟩
  rcases h with h | ⟨eq,h⟩
  · exact ⟨h.le,optimal_depth_order optimal (words_leaf ha) (words_leaf hb) h⟩
  · exact ⟨eq.le,h⟩

end CLRS.Greedy.Huffman
