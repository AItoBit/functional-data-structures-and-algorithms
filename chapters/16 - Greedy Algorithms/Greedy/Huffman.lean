import Greedy.HuffmanExchange
import Mathlib.Tactic.NormNum

namespace CLRS.Greedy.Huffman

def sort (q : List Tree) : List Tree :=
  q.mergeSort (fun a b => decide (weight a ≤ weight b))

theorem sort_perm (q : List Tree) : (sort q).Perm q := List.mergeSort_perm _ _

theorem sort_order (q : List Tree) : (sort q).Pairwise (fun a b => weight a ≤ weight b) := by
  simpa [sort] using List.sorted_mergeSort
    (le := fun (a b : Tree) => decide (weight a ≤ weight b))
    (fun a b c ab bc => decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
    (fun a b => by simpa using le_total (weight a) (weight b)) q

/-- Each merge removes the two least-weight trees and adds their union.
The executable reference implementation sorts its forest on each pass. -/
def run : ℕ → List Tree → Tree
  | 0, q => q.headD (.leaf 0)
  | fuel+1, q =>
    match sort q with
    | [] => .leaf 0
    | [a] => a
    | a :: b :: rest => run fuel (.fork a b :: rest)

def contents (q : List Tree) := q.flatMap leaves

def forestCost (q : List Tree) := (q.map cost).sum

theorem contents_perm {q r : List Tree} (h : q.Perm r) : (contents q).Perm (contents r) :=
  h.flatMap (fun x _ => List.Perm.refl (leaves x))

theorem forestCost_perm {q r : List Tree} (h : q.Perm r) : forestCost q = forestCost r :=
  (h.map cost).sum_eq

theorem merged_leaves {a b : Tree} {rest : List Tree} :
    contents (.fork a b :: rest) = contents (a :: b :: rest) := by
  simp [contents,leaves,List.append_assoc]

theorem merged_cost {a b : Tree} {rest : List Tree} :
    forestCost (.fork a b :: rest) = forestCost (a :: b :: rest) + weight a + weight b := by
  simp [forestCost,cost]; omega

theorem run_spec (fuel : ℕ) (q : List Tree) (hn : q ≠ []) (enough : q.length ≤ fuel) :
    (leaves (run fuel q)).Perm (contents q) ∧
      ∀ tree : Tree, (leaves tree).Perm (q.map weight) →
        cost (run fuel q) ≤ forestCost q + cost tree := by
  induction fuel generalizing q with
  | zero =>
    cases q with
    | nil => contradiction
    | cons hd tl => simp at enough
  | succ fuel ih =>
    have p := sort_perm q
    have order := sort_order q
    cases e : sort q with
    | nil =>
      have : q = [] := by simpa [e] using p.symm
      contradiction
    | cons a xs =>
      cases xs with
      | nil =>
        rw [e] at p
        rw [run,e]
        exact ⟨by simpa [contents] using contents_perm p,
          fun tree _ => by rw [←forestCost_perm p]; simp [forestCost]⟩
      | cons b rest =>
        rw [e] at p order
        have hlen := p.length_eq
        have nextlen : (.fork a b :: rest : List Tree).length ≤ fuel := by
          simp only [List.length_cons] at hlen ⊢
          omega
        obtain ⟨keyperm,best⟩ := ih (.fork a b :: rest) (by simp) nextlen
        rw [run,e]
        refine ⟨keyperm.trans (merged_leaves ▸ contents_perm p),?_⟩
        intro tree ht
        have tab : weight a ≤ weight b := (List.pairwise_cons.mp order).1 _ (by simp)
        have tailMin (w : ℕ) (hw : w ∈ rest.map weight) : weight b ≤ w := by
          obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hw
          exact (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 _ mt
        have same : (leaves tree).Perm (weight a :: weight b :: rest.map weight) :=
          ht.trans (p.map weight).symm
        obtain ⟨c,cp,cc⟩ := cheapest_siblings _ _ _ tab tailMin tree same
        have hp : (leaves (plug c (.leaf (weight a+weight b)))).Perm
            ((.fork a b :: rest : List Tree).map weight) := by
          simpa [leaves,weight] using (plug_leaves c (.leaf (weight a+weight b))).trans
            (cp.cons (weight a+weight b))
        have bound := best (plug c (.leaf (weight a+weight b))) hp
        change cost (run fuel (.fork a b :: rest)) ≤ forestCost q + cost tree
        rw [merged_cost, forestCost_perm p] at bound
        have decomp := contract_cost c (weight a) (weight b)
        omega

def encode (weights : List ℕ) : Tree :=
  run weights.length (weights.map Tree.leaf)

theorem contents_leaf (weights : List ℕ) : contents (weights.map Tree.leaf) = weights := by
  induction weights with
  | nil => rfl
  | cons w ws ih => simpa [contents,leaves,List.flatMap_cons] using congrArg (w :: ·) ih

theorem weight_leaf (weights : List ℕ) : (weights.map Tree.leaf).map weight = weights := by
  induction weights with
  | nil => rfl
  | cons w ws ih => simp [weight,ih]

theorem cost_leaf (weights : List ℕ) : forestCost (weights.map Tree.leaf) = 0 := by
  induction weights with
  | nil => rfl
  | cons w ws ih => simpa [forestCost,cost] using ih

theorem encode_optimal (weights : List ℕ) (h : weights ≠ []) :
    (leaves (encode weights)).Perm weights ∧ ∀ t, (leaves t).Perm weights →
      cost (encode weights) ≤ cost t := by
  obtain ⟨p,o⟩ := run_spec weights.length (weights.map Tree.leaf) (by simpa using h) (by simp)
  refine ⟨by simpa [encode,contents_leaf] using p,?_⟩
  intro t ht
  have b := o t (by rw [weight_leaf]; exact ht)
  simpa [encode,cost_leaf] using b

theorem encode_example :
    cost (encode [45,13,12,16,9,5]) = 224 := by
  norm_num [encode, run, sort, List.mergeSort, List.merge, cost, weight]

end CLRS.Greedy.Huffman
