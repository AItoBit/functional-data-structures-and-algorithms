import GraphAlgorithms.DFSBridges

namespace CLRS.GraphAlgorithms.DFS

def withoutVertex [DecidableEq α] (adj : α → List α) (r u : α) : List α :=
  if u = r then [] else (adj u).filter fun v => decide (v ≠ r)

theorem withoutVertex_mem [DecidableEq α] {adj : α → List α} {r u v : α} :
    v ∈ withoutVertex adj r u ↔ u ≠ r ∧ v ≠ r ∧ v ∈ adj u := by
  by_cases e : u = r <;> simp [withoutVertex,e,and_comm]

theorem withoutVertex_sym [DecidableEq α] {adj : α → List α} {r : α}
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b) (u v : α)
    (h : v ∈ withoutVertex adj r u) : u ∈ withoutVertex adj r v := by
  obtain ⟨a,b,c⟩ := withoutVertex_mem.mp h
  exact withoutVertex_mem.mpr ⟨b,a,sym u v c⟩

/-- Deleting an already-seen vertex leaves every discovery in the
remaining forest unchanged. It removes only skipped targets. -/
theorem Explore.avoid [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {ts : Forest α} {r : α}
    (e : Explore adj xs s t ts) (seen : r ∈ s) :
    Explore (withoutVertex adj r) (xs.filter (fun v => decide (v ≠ r))) s t ts := by
  induction e with
  | nil => exact .nil
  | @skip s x xs t trees hx e ih =>
    by_cases eq : x = r
    · simpa [List.filter_cons,eq] using ih seen
    · simpa [List.filter_cons,eq] using Explore.skip hx (ih seen)
  | @visit s v mid children xs t rest white child tail ihc ihr =>
    have ne : v ≠ r := fun eq => white (eq.symm ▸ seen)
    have h := ihc (Finset.mem_insert_of_mem seen)
    have h' := ihr (child.monotone (Finset.mem_insert_of_mem seen))
    rw [← show withoutVertex adj r v = (adj v).filter (fun x => decide (x ≠ r)) by
      simp [withoutVertex,ne]] at h
    simpa [List.filter_cons,ne] using Explore.visit white h h'

def Articulation [DecidableEq α] (adj : α → List α) (r : α) : Prop :=
  ∃ a b, a ≠ r ∧ b ≠ r ∧ ¬Walk (withoutVertex adj r) a b

theorem Explore.root_articulation [DecidableEq α] {adj : α → List α}
    {r : α} {out : Finset α} {cs : Forest α}
    (e : Explore adj (adj r) {r} out cs)
    (cover : ∀ v, v ≠ r → v ∈ preorder cs)
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b) :
    Articulation adj r ↔ 2 ≤ cs.length := by
  have avoided := e.avoid (r := r) (Finset.mem_singleton_self _)
  have both {a b : α} (ha : a ≠ r) (walk : Walk (withoutVertex adj r) a b) :
      rootOf cs a = rootOf cs b := by
    induction walk with
    | here => rfl
    | @next u v z edge _ ih =>
      have nv := (withoutVertex_mem.mp edge).2.1
      have same := avoided.root_edges (withoutVertex_sym sym) u v (cover u ha) (cover v nv) edge
      exact same.trans (ih nv)
  cases eq : cs with
  | nil =>
    constructor
    · rintro ⟨a,b,ha,hb,_⟩
      have h := cover a ha
      simp [eq] at h
    · simp
  | cons first tail =>
    cases first with
    | node a ac =>
      cases tail with
      | nil =>
        constructor
        · rintro ⟨u,v,hu,hv,notWalk⟩
          have lab₁ : rootOf cs u = some a := by
            have := cover u hu
            simp [eq] at this
            simp [eq,rootOf,this]
          have lab₂ : rootOf cs v = some a := by
            have := cover v hv
            simp [eq] at this
            simp [eq,rootOf,this]
          exact (notWalk ((avoided.root_path u a lab₁).reverse (withoutVertex_sym sym) |>.trans
            (avoided.root_path v a lab₂))).elim
        · simp
      | cons second tail =>
        cases second with
        | node b bc =>
          constructor
          · simp
          · intro _
            have nodup := e.nodup
            simp only [eq,preorder_cons,Tree.preorder_node,List.cons_append,List.nodup_cons,
              List.nodup_append,List.mem_append,List.mem_cons,not_or,List.disjoint_left] at nodup
            have ne : a ≠ b := nodup.1.2.1
            have no : b ∉ preorder ac := by
              intro hin
              exact (nodup.2.2.2 hin).1 rfl
            have aroot : rootOf cs a = some a := by simp [eq,rootOf]
            have broot : rootOf cs b = some b := by
              simp [eq,rootOf,Ne.symm ne,no]
            have fresh {v} (h : v ∈ preorder cs) : v ≠ r := by
              intro eq
              exact e.fresh v h (by simp [eq])
            have ha := fresh (v := a) (by simp [eq])
            have hb := fresh (v := b) (by simp [eq])
            refine ⟨a,b,ha,hb,?_⟩
            intro w
            exact ne (Option.some.inj (aroot.symm.trans ((both ha w).trans broot)))

end CLRS.GraphAlgorithms.DFS
