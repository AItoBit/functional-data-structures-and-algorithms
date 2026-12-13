import SpanningTrees.KruskalArray
import Mathlib.Data.List.FinRange
import Init.Data.Vector.Lemmas

/-! Indexed counting buckets for Kruskal with bounded integer weights.
A single placement is a constant number of array cell accesses in the usual
unshared-array model. Enumerating all buckets visits each stored edge once. -/
namespace CLRS.SpanningTrees

section Buckets
variable {E : Type*}

def buckets (W : ℕ) (key : E → ℕ) : List E → Vector (List E) (W+1)
  | [] => Vector.replicate (W+1) []
  | e::es =>
    let b := buckets W key es
    if h : key e < W+1 then b.set (key e) (e::b[key e]) else b

theorem buckets_key (W : ℕ) (key : E → ℕ) (es : List E) (i : Fin (W+1)) :
    ∀ e ∈ (buckets W key es)[i.val], key e = i.val := by
  induction es with
  | nil => simp [buckets]
  | cons a es ih =>
    rw [buckets]
    split <;> rename_i ha
    · by_cases eq : key a = i.val
      · rw [Vector.getElem_set]
        simp only [eq,if_pos rfl,dif_pos rfl, List.mem_cons]
        intro e hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact eq
        · exact ih e hm
      · rw [Vector.getElem_set_ne _ _ eq]
        exact ih
    · exact ih

theorem list_push_bucket {E : Type*} (ls : List (List E)) (i : ℕ)
    (hi : i < ls.length) (e : E) :
    (ls.set i (e::ls[i])).flatten.Perm (e::ls.flatten) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [List.set_cons_succ,List.getElem_cons_succ,List.flatten_cons]
      exact (h.append_left a).trans List.perm_middle

def countingOrder (W : ℕ) (key : E → ℕ) (es : List E) : List E :=
  (buckets W key es).toList.flatten

theorem countingOrder_perm (W : ℕ) (key : E → ℕ) (es : List E) (bound : ∀ e ∈ es, key e ≤ W) :
    (countingOrder W key es).Perm es := by
  induction es with
  | nil => simp [countingOrder,buckets]
  | cons a as ih =>
    have h : key a < W+1 := Nat.lt_succ_of_le (bound a (by simp))
    unfold countingOrder at *
    rw [buckets,dif_pos h,Vector.toList_set]
    have pm := list_push_bucket (buckets W key as).toList (key a) (by simpa using h) a
    refine pm.trans ((ih (fun e he => bound e (by simp [he]))).cons a)

theorem indexed_toList {E : Type*} {n : ℕ} (a : Vector E n) :
    a.toList = (List.finRange n).map (fun i : Fin n => a[i.val]) := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp

theorem countingOrder_sorted (W : ℕ) (key : E → ℕ) (es : List E) :
    (countingOrder W key es).Pairwise (fun a b => key a ≤ key b) := by
  unfold countingOrder
  rw [indexed_toList]
  change ((List.finRange (W+1)).flatMap (fun i : Fin (W+1) => (buckets W key es)[i.val])).Pairwise _
  rw [List.pairwise_flatMap]
  constructor
  · intro a ha
    have uniform {ls : List E} (h : ∀ e ∈ ls, key e = a.val) : ls.Pairwise (fun a b => key a ≤ key b) := by
      induction ls with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        refine List.Pairwise.cons (fun y hy => ?_) (ih (fun y hy => h y (by simp [hy])))
        rw [h x (by simp), h y (by simp [hy])]
    exact uniform (buckets_key W key es a)
  · have h := List.pairwise_le_finRange (W+1)
    apply h.imp
    intro a b hab x hx y hy
    rwa [buckets_key W key es a x hx,buckets_key W key es b y hy]

/-- Initializing and enumerating the bucket table each scan W+1 cells;
each edge contributes one insertion and one emitted entry. -/
def bucketCharge (W edges : ℕ) : ℕ := 2*(W+1)+2*edges

theorem boundedRange_work (W edges vertices : ℕ) (h : W ≤ vertices) :
    bucketCharge W edges ≤ 2*(vertices+1)+2*edges := by
  unfold bucketCharge
  omega

end Buckets

namespace KruskalIndexed
variable {E : Type*} [DecidableEq E] {n : ℕ}

open CLRS.DisjointSets.Ackermann in
/-- Bucket-ordered Kruskal returns an MST with linear bucket overhead
and the inverse-Ackermann charge of the indexed union-find scan. -/
theorem bucket_scan_optimal (ends : E → Fin n × Fin n) (key : E → ℕ)
    (W : ℕ) (es : List E) (bound : ∀ e ∈ es, key e ≤ W)
    (connected : Connected ends es.toFinset) :
    ∃ t c, scan ends (countingOrder W key es) (start n) = some (t,c) ∧
      Optimal ends (fun e => (key e : ℤ)) es.toFinset t.selected ∧
      n+c+bucketCharge W es.length ≤ (n+es.length)*(3*alpha n+5)+bucketCharge W es.length := by
  let order := countingOrder W key es
  let w : E → ℤ := fun e => key e
  have pm := countingOrder_perm W key es bound
  have so : order.Pairwise (fun a b => w a ≤ w b) := by
    exact (countingOrder_sorted W key es).imp fun h => Int.ofNat_le.mpr h
  have valid : (start (E:=E) n).forest.view.Valid := by
    simpa [start,CLRS.DisjointSets.Forest.ArrayState.make_view] using CLRS.DisjointSets.Forest.make_valid n
  obtain ⟨u,c,hr,_,agrees⟩ := scan_correct ends order (start n)
      KruskalState.start valid (start_agrees n)
  obtain ⟨T,ht⟩ := optimal_exists (w:=w) connected
  obtain ⟨T',ht',st'⟩ := kruskalScan_safe ends w es.toFinset order KruskalState.start
    (labels_start ends) so
    (fun e he => List.mem_toFinset.mpr (pm.subset he))
    (fun e he => Or.inl (pm.symm.subset (List.mem_toFinset.mp he)))
    ⟨T,ht,Finset.empty_subset _⟩
  have co : Connected ends (kruskalScan ends order KruskalState.start).selected := by
    intro x y
    apply (connected x y).replace
    intro e he
    exact (kruskalScan_correctReach ends _ KruskalState.start (labels_start ends)).2.2 _ (pm.symm.subset (List.mem_toFinset.mp he))
  have opt : Optimal ends w es.toFinset u.selected :=
    (agrees.1.trans (tree_subset_eq ht'.2.1 co st')).symm ▸ ht'
  have cost := scan_cost_refines ends order (start n)
  rw [hr] at cost
  have ref : runOps (CLRS.DisjointSets.Forest.make n)
      (order.map fun e => Op.union (ends e).1 (ends e).2) = some (u.forest.view,c) := by
    simpa [start,CLRS.DisjointSets.Forest.ArrayState.make_view] using cost.symm
  have b := disjoint_set_sequence_bound ref
  rw [List.length_map,pm.length_eq] at b
  exact ⟨u,c,hr,opt,Nat.add_le_add_right b _⟩

end KruskalIndexed
end CLRS.SpanningTrees
