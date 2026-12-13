import GraphAlgorithms.TopoDFS
import GraphAlgorithms.Representation

namespace CLRS.GraphAlgorithms.ReachableMinimum

open DFS SCC Topo

def IsClosed (adj : Fin n → List (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ adj x, y ∈ s

theorem reach_closed {adj : Fin n → List (Fin n)} {s : Finset (Fin n)}
    (closed : IsClosed adj s) {x y : Fin n} (h : Reach (ofAdj adj) x y) (hx : x ∈ s) :
    y ∈ s := by
  induction h with
  | refl => exact hx
  | edge h => exact closed _ hx _ (of_decide_eq_true h)
  | trans hm p q ip iq => exact iq (ip hx)

def annotate : Forest (Fin n) → List (Fin n × Fin n)
  | [] => []
  | (.node root children)::rest =>
    ((.node root children : Tree (Fin n)).preorder.map fun v => (v,root)) ++ annotate rest

theorem annotation_keys (trees : Forest (Fin n)) :
    (annotate trees).map Prod.fst = preorder trees := by
  induction trees with
  | nil => simp [annotate,preorder_nil]
  | cons t ts ih =>
    cases t with
    | node a cs => simp [annotate,preorder_cons,ih,List.map_map,Function.comp_def]

/-- Every new DFS tree gets the smallest root capable of reaching its
vertices. Closure of the earlier trees rules out already-scanned roots. -/
theorem sweep {adj : Fin n → List (Fin n)} {xs : List (Fin n)}
    {s t : Finset (Fin n)} {trees : Forest (Fin n)}
    (e : Explore adj xs s t trees) (closed : IsClosed adj s) (ord : xs.Pairwise (· ≤ ·))
    (v r : Fin n) (tag : (v,r) ∈ annotate trees) :
    r ∈ xs ∧ Reach (ofAdj adj) r v ∧
      ∀ a ∈ xs, Reach (ofAdj adj) a v → r ≤ a := by
  induction e with
  | nil => simp [annotate] at tag
  | @skip s a xs t trees ha tail ih =>
    have ⟨rm,rv,least⟩ := ih closed (List.pairwise_cons.mp ord).2 tag
    refine ⟨List.mem_cons_of_mem _ rm, rv, ?_⟩
    intro b bm reach
    rcases List.mem_cons.mp bm with rfl | bm
    · have nv : v ∉ s := by
        have h : v ∈ (annotate trees).map Prod.fst := List.mem_map.mpr ⟨(v,r),tag,rfl⟩
        rw [annotation_keys] at h
        exact tail.fresh v h
      exact (nv (reach_closed closed reach ha)).elim
    · exact least b bm reach
  | @visit s a u children xs t rest ha child tail ic it =>
    have ac : a ∈ u := child.monotone (Finset.mem_insert_self _ _)
    have cl : IsClosed adj u := by
      intro b hb c hc
      rcases (child.mem_iff b).mp hb with old | new
      · rcases Finset.mem_insert.mp old with rfl | old
        · exact child.candidates c hc
        · exact child.monotone (Finset.mem_insert_of_mem (closed b old c hc))
      · exact child.closed b new c hc
    rcases List.mem_append.mp tag with first | later
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp first
      have br : b = v := congrArg Prod.fst eq
      have ar : a = r := congrArg Prod.snd eq
      subst b
      subst r
      refine ⟨by simp, ?_, ?_⟩
      · rw [Tree.preorder_node] at hb
        rcases List.mem_cons.mp hb with rfl | hv
        · exact .refl _
        · obtain ⟨x,m,p⟩ := explore_reaches child v hv
          exact reach_trans (.edge (decide_eq_true m)) p
      · intro x hx _
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact (List.pairwise_cons.mp ord).1 _ hx
    · obtain ⟨rm,rv,least⟩ := it cl (List.pairwise_cons.mp ord).2 later
      refine ⟨List.mem_cons_of_mem _ rm,rv,?_⟩
      intro x hx p
      rcases List.mem_cons.mp hx with rfl | hx
      · have nv : v ∉ u := by
          have h : v ∈ (annotate rest).map Prod.fst := List.mem_map.mpr ⟨(v,r),later,rfl⟩
          rw [annotation_keys] at h
          exact tail.fresh v h
        exact (nv (reach_closed cl p ac)).elim
      · exact least x hx p

def minima (adj : Representation.Adj n) : List (Fin n × Fin n) :=
  annotate (forest (Representation.transposeAdj adj) (List.finRange n))

theorem transpose_agrees (adj : Representation.Adj n) :
    ofAdj (Representation.transposeAdj adj) = SCC.transpose (ofAdj adj) := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp [ofAdj,SCC.transpose,Representation.transpose_correct]

theorem minima_correct (adj : Representation.Adj n) (v r : Fin n)
    (h : (v,r) ∈ minima adj) :
    Reach (ofAdj adj) v r ∧ ∀ a, Reach (ofAdj adj) v a → r ≤ a := by
  obtain ⟨_,reach,least⟩ :=
    sweep (forest_spec (Representation.transposeAdj adj) (List.finRange n))
      (by simp [IsClosed]) (List.pairwise_le_finRange n) v r h
  rw [transpose_agrees] at reach least
  exact ⟨(transpose_reach _ _ _).mp reach,fun a p =>
    least a (List.mem_finRange a) ((transpose_reach _ _ _).mpr p)⟩

theorem minima_total (adj : Representation.Adj n) (v : Fin n) :
    ∃ r, (v,r) ∈ minima adj := by
  have h := forest_complete (Representation.transposeAdj adj) (List.finRange n) List.mem_finRange v
  rw [← annotation_keys] at h
  obtain ⟨⟨a,r⟩,mem,e⟩ := List.mem_map.mp h
  change a = v at e
  exact ⟨r,e ▸ mem⟩

end CLRS.GraphAlgorithms.ReachableMinimum
