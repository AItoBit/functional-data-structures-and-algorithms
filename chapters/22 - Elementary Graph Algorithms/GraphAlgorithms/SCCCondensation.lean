import GraphAlgorithms.SCCKosaraju

namespace CLRS.GraphAlgorithms.SCC

open Topo

/-- An edge in the component graph, expressed on representatives.
The result is independent of which class members are used as representatives. -/
def componentEdge (edge : Digraph (Fin n)) (a b : Fin n) : Prop :=
  ¬ Same edge a b ∧ ∃ x y, Same edge a x ∧ Same edge b y ∧ edge x y = true

theorem componentEdge_transpose (e : Digraph (Fin n)) (a b : Fin n) :
    componentEdge (transpose e) a b ↔ componentEdge e b a := by
  simp only [componentEdge,transpose_components,transpose]
  constructor
  · rintro ⟨no,x,y,hx,hy,h⟩
    exact ⟨fun p => no (same_symm p),y,x,hy,hx,h⟩
  · rintro ⟨no,y,x,hy,hx,h⟩
    exact ⟨fun p => no (same_symm p),x,y,hx,hy,h⟩

theorem componentEdge_reach {e : Digraph (Fin n)} {a b : Fin n} (h : componentEdge e a b) :
    Reach e a b ∧ ¬ Reach e b a := by
  obtain ⟨no,x,y,hx,hy,arc⟩ := h
  have p := reach_trans hx.1 (reach_trans (.edge arc) hy.2)
  exact ⟨p,fun q => no ⟨p,q⟩⟩

theorem edge_or_stay {e : Digraph (Fin n)} {a b x y : Fin n}
    (hx : Same e a x) (hy : Same e b y) (p : e x y = true) :
    Same e a b ∨ componentEdge e a b := by
  classical
  by_cases q : Same e a b
  · exact .inl q
  · exact .inr ⟨q,x,y,hx,hy,p⟩

/-- Following component-graph edges cannot return to its starting component. -/
inductive ComponentWalk (e : Digraph (Fin n)) : Fin n → Fin n → Prop
  | one : componentEdge e a b → ComponentWalk e a b
  | step : componentEdge e a b → ComponentWalk e b c → ComponentWalk e a c

theorem componentWalk_reach {e : Digraph (Fin n)} {a b : Fin n} (p : ComponentWalk e a b) :
    Reach e a b ∧ ¬ Reach e b a := by
  induction p with
  | one h => exact componentEdge_reach h
  | step h q iq =>
    obtain ⟨p,no⟩ := componentEdge_reach h
    exact ⟨reach_trans p iq.1,fun back => no (reach_trans iq.1 back)⟩

theorem condensation_acyclic (e : Digraph (Fin n)) (a : Fin n) :
    ¬ ComponentWalk e a a := fun p => (componentWalk_reach p).2 (.refl a)

/-- The adjacency of a topologically indexed DAG points from lower indices
to greater indices. Relabeling the condensation graph yields this setup. -/
def Ascending (edge : Digraph (Fin n)) : Prop :=
  ∀ a b, edge a b = true → a.val < b.val

def Semiconnected (edge : Digraph (Fin n)) : Prop :=
  ∀ a b, Reach edge a b ∨ Reach edge b a

theorem reach_index_mono {edge : Digraph (Fin n)} (sorted : Ascending edge)
    {a b : Fin n} (p : Reach edge a b) : a.val ≤ b.val := by
  induction p with
  | refl a => exact Nat.le_refl _
  | edge h => exact (sorted _ _ h).le
  | trans _ _ _ l r => exact l.trans r

theorem consecutive_bridge {edge : Digraph (Fin n)} (sorted : Ascending edge)
    {a b : Fin n} (p : Reach edge a b) (next : a.val+1=b.val) : edge a b = true := by
  induction p with
  | refl => omega
  | edge h => exact h
  | @trans z a b hz l r il ir =>
    have p := reach_index_mono sorted l
    have q := reach_index_mono sorted r
    by_cases h : a = z
    · subst z
      exact ir next
    · have h' : a.val ≠ z.val := fun e => h (Fin.ext e)
      have eq : z=b := Fin.ext (by omega)
      subst b
      exact il next

theorem consecutive_reach {edge : Digraph (Fin n)}
    (good : ∀ a b : Fin n, a.val+1=b.val → edge a b = true)
    (a b : Fin n) (ab : a.val ≤ b.val) : Reach edge a b := by
  by_cases h : a=b
  · subst b
    exact .refl _
  · have ne : a.val ≠ b.val := fun q => h (Fin.ext q)
    let q : Fin n := ⟨a.val+1,by omega⟩
    exact reach_trans (.edge (good a q rfl)) (consecutive_reach good q b (by dsimp [q]; omega))
termination_by b.val-a.val
decreasing_by omega

/-- It suffices to check edges between consecutive components in any
topological order. -/
theorem semiconnected_iff_consecutive (e : Digraph (Fin n)) (sorted : Ascending e) :
    Semiconnected e ↔ ∀ a b : Fin n, a.val+1=b.val → e a b = true := by
  constructor
  · intro all a b next
    rcases all a b with p | p
    · exact consecutive_bridge sorted p next
    · have h := reach_index_mono sorted p
      omega
  · intro all a b
    by_cases h : a.val ≤ b.val
    · exact .inl (consecutive_reach all a b h)
    · exact .inr (consecutive_reach all b a (by omega))

def consecutiveCheck (e : Digraph (Fin n)) : Bool :=
  (List.finRange n).all fun a =>
    if h : a.val+1 < n then e a ⟨a.val+1,h⟩ else true

theorem consecutiveCheck_correct (e : Digraph (Fin n)) (sorted : Ascending e) :
    consecutiveCheck e = true ↔ Semiconnected e := by
  rw [semiconnected_iff_consecutive e sorted]
  constructor
  · intro h a b ab
    have q := (List.all_eq_true.mp h) a (List.mem_finRange a)
    have bound : a.val+1 < n := by rw [ab]; exact b.isLt
    simp only [dif_pos bound] at q
    exact (show (⟨a.val+1,bound⟩ : Fin n) = b from Fin.ext ab) ▸ q
  · intro h
    apply List.all_eq_true.mpr
    intro a _
    split
    · exact h a _ rfl
    · rfl

end CLRS.GraphAlgorithms.SCC
