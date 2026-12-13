import GraphAlgorithms.SCCFinish

namespace CLRS.GraphAlgorithms.SCC

open DFS Topo
open scoped Classical

def transposeAdj (adj : Fin n → List (Fin n)) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun y => decide (x ∈ adj y)

theorem mem_transposeAdj (adj : Fin n → List (Fin n)) (x y : Fin n) :
    y ∈ transposeAdj adj x ↔ x ∈ adj y := by
  simp [transposeAdj,List.mem_finRange]

theorem ofAdj_transpose (adj : Fin n → List (Fin n)) :
    ofAdj (transposeAdj adj) = transpose (ofAdj adj) := by
  funext x y
  simp [ofAdj,transpose,mem_transposeAdj]

theorem transpose_same (adj : Fin n → List (Fin n)) (x y : Fin n) :
    Same (ofAdj (transposeAdj adj)) x y ↔ Same (ofAdj adj) x y := by
  rw [ofAdj_transpose,transpose_components]

def ComponentOrder (adj : Fin n → List (Fin n)) (xs : List (Fin n)) : Prop :=
  ∀ a b u v, ¬ Same (ofAdj adj) a b →
    Same (ofAdj adj) a u → Same (ofAdj adj) b v → v ∈ adj u →
    firstClass (ofAdj adj) a xs < firstClass (ofAdj adj) b xs

theorem revPost_component_order (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ a, a ∈ order) : ComponentOrder adj (revPost (forest adj order)) := by
  intro a b u v dis au bv edge
  apply firstClass_order dis au bv edge (forest_spec adj order)
  · simp
  · simp
  · exact ⟨a,forest_complete adj order all _,same_refl _ _⟩
  · exact ⟨b,forest_complete adj order all _,same_refl _ _⟩

def Saturated (adj : Fin n → List (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b, Same (ofAdj adj) a b → b ∈ s

theorem Explore.stays {adj : Fin n → List (Fin n)} {xs : List (Fin n)}
    {s t : Finset (Fin n)} {trees : Forest (Fin n)} (e : Explore adj xs s t trees)
    (P : Fin n → Prop) (closed : ∀ x, P x → ∀ y ∈ adj x, P y)
    (white : ∀ x ∈ s, P x) (can : ∀ x ∈ xs, P x) : ∀ x ∈ t, P x := by
  induction e with
  | nil => exact white
  | skip _ e ih => exact ih white (fun x hx => can x (List.mem_cons_of_mem _ hx))
  | @visit s v t cs xs r ts hv child tail ic it =>
    have vp := can v List.mem_cons_self
    exact it (ic (fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h ▸ vp) (white x))
      (closed v vp)) (fun x hx => can x (List.mem_cons_of_mem _ hx))

theorem sameImplies_white {adj : Fin n → List (Fin n)} {s : Finset (Fin n)}
    (sat : Saturated adj s) {a x : Fin n} (fresh : a ∉ s) (hax : Same (ofAdj adj) a x) :
    x ∉ s := fun hit => fresh (sat x hit a (same_symm hax))

/-- An edge in the transpose out of the selected component can only point
to that component or to one already seen. -/
theorem next_component_closed (adj : Fin n → List (Fin n)) {all pre tail : List (Fin n)}
    {s : Finset (Fin n)} {a : Fin n}
    (assoc : pre ++ a :: tail = all) (ord : ComponentOrder adj all)
    (sat : Saturated adj s) (prior : ∀ x ∈ pre, x ∈ s) (fresh : a ∉ s)
    {x y : Fin n} (hax : Same (ofAdj adj) a x) (edge : y ∈ transposeAdj adj x) :
    y ∈ s ∨ Same (ofAdj adj) a y := by
  classical
  by_cases same : Same (ofAdj adj) a y
  · exact .inr same
  · left
    have q := ord y a y x (fun h => same (same_symm h)) (same_refl _ _) hax ((mem_transposeAdj adj x y).mp edge)
    rw [← assoc, firstClass_append, firstClass_append] at q
    have hna : ¬ Hit (ofAdj adj) a pre := by
      rintro ⟨z,hz,haz⟩
      exact fresh (sat z (prior z hz) a (same_symm haz))
    rw [if_neg hna,firstClass_cons (ofAdj adj) a a tail, if_pos (same_refl _ _)] at q
    by_cases h : Hit (ofAdj adj) y pre
    · obtain ⟨z,hz,hyz⟩ := h
      exact sat z (prior z hz) y (same_symm hyz)
    · rw [if_neg h] at q
      omega

def IsComponent (edge : Digraph (Fin n)) (xs : List (Fin n)) : Prop :=
  xs ≠ [] ∧ ∀ x ∈ xs, ∀ y, y ∈ xs ↔ Same edge x y

theorem component_at (adj : Fin n → List (Fin n)) (a : Fin n) (cs : Forest (Fin n))
    (exactness : ∀ y, y ∈ a :: preorder cs ↔ Same (ofAdj adj) a y) :
    IsComponent (ofAdj adj) (a :: preorder cs) := by
  refine ⟨by simp,?_⟩
  intro x hx y
  have ax := (exactness x).mp hx
  exact (exactness y).trans ⟨fun ay => same_trans (same_symm ax) ay, same_trans ax⟩

theorem transpose_forest_components (adj : Fin n → List (Fin n)) (all : List (Fin n))
    (ord : ComponentOrder adj all)
    {order : List (Fin n)} {s t : Finset (Fin n)} {ts : Forest (Fin n)}
    (e : Explore (transposeAdj adj) order s t ts)
    (pre : List (Fin n)) (decomp : pre ++ order = all)
    (sat : Saturated adj s) (prior : ∀ x ∈ pre, x ∈ s) :
    Saturated adj t ∧ ∀ tree ∈ ts, IsComponent (ofAdj adj) tree.preorder := by
  induction e generalizing pre with
  | nil => exact ⟨sat,by simp⟩
  | @skip s x xs t ts h e ih =>
    exact ih (pre++[x]) (by simpa [List.append_assoc] using decomp) sat
      (by intro y hy; rcases List.mem_append.mp hy with hy | hy; exact prior y hy; simpa using List.mem_singleton.mp hy ▸ h)
  | @visit s a m cs xs t ts h child tail ic it =>
    let P : Fin n → Prop := fun x => x ∈ s ∨ Same (ofAdj adj) a x
    have sourceClose {x y} (ax : Same (ofAdj adj) a x) (xy : y ∈ transposeAdj adj x) :
        y ∈ s ∨ Same (ofAdj adj) a y :=
      next_component_closed adj decomp ord sat prior h ax xy
    -- The public DFS invariant is sharpened with the vertices already
    -- seen. Edges out of those vertices do not need to be traversed.
    have bounds : ∀ x ∈ m, P x := by
      have tracked {xs : List (Fin n)} {s' t' : Finset (Fin n)} {ts : Forest (Fin n)}
          (run : Explore (transposeAdj adj) xs s' t' ts)
          (seed : ∀ x ∈ s', P x) (includes : s ⊆ s')
          (candidates : ∀ x ∈ xs, P x) : ∀ x ∈ t', P x := by
        induction run with
        | nil => exact seed
        | skip _ _ ih => exact ih seed includes (fun x hx => candidates x (List.mem_cons_of_mem _ hx))
        | @visit sm v tm children vs r rest hv deeper next deepi nexti =>
          have va := (candidates v List.mem_cons_self).resolve_left (fun h => hv (includes h))
          have more := deepi (fun x hx => (Finset.mem_insert.mp hx).elim
            (fun he => he ▸ Or.inr va) (seed x)) (includes.trans (Finset.subset_insert _ _))
            (fun x hx => sourceClose va hx)
          exact nexti more (includes.trans ((Finset.subset_insert _ _).trans deeper.monotone))
            (fun x hx => candidates x (List.mem_cons_of_mem _ hx))
      exact tracked child (fun x hx => (Finset.mem_insert.mp hx).elim
        (fun h => h ▸ Or.inr (same_refl _ _)) Or.inl)
        (Finset.subset_insert _ _) (fun x hx => sourceClose (same_refl _ _) hx)
    have exactness : ∀ y, y ∈ a :: preorder cs ↔ Same (ofAdj adj) a y := by
      intro y
      constructor
      · intro hit
        rcases List.mem_cons.mp hit with rfl | hit
        · exact same_refl _ _
        · refine (bounds y ((child.mem_iff y).mpr (.inr hit))).resolve_left ?_
          intro old
          exact child.fresh y hit (Finset.mem_insert_of_mem old)
      · intro same
        have white : ∀ x, Same (ofAdj (transposeAdj adj)) a x → x ∉ s :=
          fun x ax => sameImplies_white sat h ((transpose_same adj a x).mp ax)
        have eq := (transpose_same adj a y).mpr same
        simpa using child.visit_white_path (white_same white eq.1 (same_refl _ _) eq)
    have sat' : Saturated adj m := by
      intro x hx y xy
      rcases bounds x hx with old | ax
      · exact child.monotone (Finset.mem_insert_of_mem (sat x old y xy))
      · rcases List.mem_cons.mp ((exactness y).mpr (same_trans ax xy)) with rfl | hy
        · exact child.monotone (Finset.mem_insert_self _ _)
        · exact (child.mem_iff y).mpr (.inr hy)
    have seen' : ∀ x ∈ pre++[a], x ∈ m := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact child.monotone (Finset.mem_insert_of_mem (prior x hx))
      · obtain rfl := List.mem_singleton.mp hx
        exact child.monotone (Finset.mem_insert_self _ _)
    obtain ⟨after,rest⟩ := it (pre++[a]) (by simpa [List.append_assoc] using decomp) sat' seen'
    refine ⟨after,?_⟩
    intro tree mt
    rcases List.mem_cons.mp mt with rfl | mt
    · rw [Tree.preorder_node]
      exact component_at adj a cs exactness
    · exact rest tree mt

/-- CLRS two-pass SCC decomposition, with trees from the second DFS
converted to their lists of vertices. -/
def kosaraju (adj : Fin n → List (Fin n)) (order : List (Fin n)) : List (List (Fin n)) :=
  (forest (transposeAdj adj) (revPost (forest adj order))).map Tree.preorder

theorem kosaraju_exact (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ a, a ∈ order) :
    (∀ c ∈ kosaraju adj order, IsComponent (ofAdj adj) c) ∧
      ∀ a, ∃ c ∈ kosaraju adj order, a ∈ c := by
  let seq := revPost (forest adj order)
  let trans := transposeAdj adj
  have cons := transpose_forest_components adj seq (revPost_component_order adj order all)
    (forest_spec trans seq) [] rfl (by simp [Saturated]) (by simp)
  refine ⟨?_,?_⟩
  · intro c hc
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hc
    exact cons.2 _ mt
  · intro a
    have h := forest_complete trans seq (fun x =>
      (revPost_perm _).mem_iff.mpr (forest_complete adj order all x)) a
    have findTree {ts : Forest (Fin n)} (x : Fin n) :
        x ∈ preorder ts → ∃ t ∈ ts, x ∈ t.preorder := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        intro h
        rw [preorder_cons] at h
        rcases List.mem_append.mp h with h | h
        · exact ⟨t,List.mem_cons_self,h⟩
        · obtain ⟨q,hq,mq⟩ := ih h
          exact ⟨q,List.mem_cons_of_mem _ hq,mq⟩
    obtain ⟨t,mt,hit⟩ := findTree a h
    exact ⟨t.preorder,List.mem_map.mpr ⟨t,mt,rfl⟩,hit⟩

end CLRS.GraphAlgorithms.SCC
