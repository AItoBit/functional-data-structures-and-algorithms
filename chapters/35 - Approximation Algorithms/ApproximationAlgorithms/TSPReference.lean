import ApproximationAlgorithms.TSP
import Mathlib.Data.Finset.Card

namespace CLRS.ApproximationAlgorithms.TSP

variable {V R : Type} [DecidableEq V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def Tree.height : Tree V → ℕ
  | .leaf _ => 1
  | .attach l r => max l.height r.height + 1

theorem height_le_orderLength (t : Tree V) : t.height ≤ t.preorder.length := by
  induction t with
  | leaf => simp [Tree.height,Tree.preorder,Tree.body]
  | attach l r il ir =>
    simp only [Tree.height,Tree.preorder,Tree.body,Tree.root,List.length_cons,List.length_append] at *
    have first : l.height ≤ l.body.length+r.body.length+1 := by omega
    have second : r.height ≤ l.body.length+r.body.length+1 := by omega
    exact Nat.succ_le_succ (max_le first second)

/-- Exhaustive reference enumeration by height. Used to execute the
proof-oriented tree interface independently of a graph/MST representation. -/
def candidates (vertices : List V) : ℕ → List (Tree V)
  | 0 => []
  | k+1 =>
      let smaller := candidates vertices k
      vertices.map Tree.leaf ++ smaller.flatMap (fun l => smaller.map (Tree.attach l))

theorem all_leaves (vertices : List V) :
    ∀ t : Tree V, (∀ v ∈ t.preorder, v ∈ vertices) →
      ∀ k, t.height ≤ k → t ∈ candidates vertices k := by
  intro t
  induction t with
  | leaf v =>
    intro h k hk
    cases k with
    | zero => simp [Tree.height] at hk
    | succ k =>
      have m : v ∈ vertices := h v (by simp [Tree.preorder,Tree.root,Tree.body])
      exact List.mem_append_left _ (List.mem_map_of_mem m)
  | attach l r il ir =>
    intro h k hk
    cases k with
    | zero => simp [Tree.height] at hk
    | succ k =>
      have depth : max l.height r.height ≤ k := Nat.le_of_succ_le_succ hk
      have hl (v) (m : v ∈ l.preorder) : v ∈ vertices := h v (by
        simp only [Tree.preorder,Tree.root,Tree.body,List.mem_cons,List.mem_append] at m ⊢
        tauto)
      have hr (v) (m : v ∈ r.preorder) : v ∈ vertices := h v (by
        simp only [Tree.preorder,Tree.root,Tree.body,List.mem_cons,List.mem_append] at m ⊢
        tauto)
      exact List.mem_append_right _ <| List.mem_flatMap.mpr
        ⟨l, il hl k ((le_max_left _ _).trans depth),
         List.mem_map_of_mem (ir hr k ((le_max_right _ _).trans depth))⟩

def good (vertices : List V) (t : Tree V) : Bool :=
  decide t.preorder.Nodup && vertices.all (· ∈ t.preorder)

theorem good_spec (vertices : List V) (complete : ∀ v, v ∈ vertices) (t : Tree V) :
    good vertices t = true ↔ t.Spanning := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Tree.Spanning,Tour,Tree.preorder]
  exact and_congr_right (fun _ => ⟨fun h v => h v (complete v),
    fun h v _ => h v⟩)

theorem eligible (vertices : List V) (complete : ∀ v, v ∈ vertices)
    {t : Tree V} (h : t.Spanning) :
    t ∈ (candidates vertices vertices.length).filter (good vertices) := by
  have a : t.preorder.toFinset ⊆ vertices.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (complete v)
  have size := Finset.card_le_card a
  have b : t.preorder.length ≤ vertices.length := by
    have nd : t.preorder.Nodup := h.1
    rw [List.toFinset_card_of_nodup nd] at size
    exact size.trans (List.toFinset_card_le vertices)
  exact List.mem_filter.mpr ⟨all_leaves vertices t (fun v _ => complete v) _
    ((height_le_orderLength t).trans b),(good_spec _ complete _).mpr h⟩

def least (c : V → V → R) : List (Tree V) → Option (Tree V)
  | [] => none
  | t::ts =>
      match least c ts with
      | none => some t
      | some u => if t.cost c ≤ u.cost c then some t else some u

theorem least_correct (c : V → V → R) (ts : List (Tree V)) :
    (∀ t, least c ts = some t → t ∈ ts ∧ ∀ s ∈ ts, t.cost c ≤ s.cost c) ∧
      (least c ts = none ↔ ts=[]) := by
  induction ts with
  | nil => simp [least]
  | cons u us ih =>
    cases h : least c us with
    | none =>
      have hu := ih.2.mp h
      simp [least,h,hu]
    | some v =>
      have hv := ih.1 v h
      by_cases uv : u.cost c ≤ v.cost c
      · simp only [least,h,uv,if_true,Option.some.injEq,Option.some_ne_none,
          List.cons_ne_nil,false_iff,not_false_eq_true,and_true]
        rintro t rfl
        refine ⟨List.mem_cons_self,?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with eq | hs
        · exact eq ▸ le_rfl
        · exact uv.trans (hv.2 s hs)
      · simp only [least,h,uv,if_false,Option.some.injEq,Option.some_ne_none,
          List.cons_ne_nil,false_iff,not_false_eq_true,and_true]
        rintro t rfl
        refine ⟨List.mem_cons_of_mem _ hv.1,?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with eq | hs
        · subst s
          exact (lt_of_not_ge uv).le
        · exact hv.2 s hs

def referenceMST (vertices : List V) (c : V → V → R) : Option (Tree V) :=
  least c ((candidates vertices vertices.length).filter (good vertices))

theorem referenceMST_correct (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (c : V → V → R) {t : Tree V} (h : referenceMST vertices c = some t) : MinimalTree c t := by
  have info := (least_correct c _).1 t h
  exact ⟨(good_spec _ complete _).mp (List.mem_filter.mp info.1).2,
    fun s hs => info.2 s (eligible vertices complete hs)⟩

theorem referenceMST_exists (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (c : V → V → R) {r : V} {xs : List V} (tour : Tour r xs) :
    ∃ t, referenceMST vertices c = some t := by
  have path : (PathTree r xs).Spanning := by simpa [Tree.Spanning] using tour
  have member := eligible vertices complete path
  cases h : referenceMST vertices c with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have e := (least_correct c _).2.mp h
    simp [e] at member

/-- Executable reference pipeline with the proved tour guarantee. The MST
enumerator is exponential; the tour phase itself is a preorder traversal. -/
def referenceTour (vertices : List V) (c : V → V → R) : Option (List V) :=
  (referenceMST vertices c).map Tree.preorderLinear

theorem referenceTour_correct (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (c : V → V → R) (metric : MetricCost c) {r : V} {xs : List V} (tour : Tour r xs) :
    ∃ q ys, referenceTour vertices c = some (q::ys) ∧ Tour q ys ∧
        via c q q ys ≤ 2*via c r r xs := by
  obtain ⟨t,ht⟩ := referenceMST_exists vertices complete c tour
  refine ⟨t.root,t.body,by simp [referenceTour,ht,Tree.preorder],?_⟩
  exact metric_two_approx c metric t (referenceMST_correct vertices complete c ht) tour

end CLRS.ApproximationAlgorithms.TSP
