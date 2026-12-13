import SpanningTrees.SecondExchange
import SpanningTrees.AlternativeConnectivity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

theorem connected_has_tree {ends : E → V × V} {s : Finset E}
    (c : Connected ends s) : ∃ t ⊆ s, Tree ends t := by
  classical
  let choices := s.powerset.filter (Connected ends)
  have nonempty : choices.Nonempty := ⟨s,by simp [choices,c]⟩
  obtain ⟨t,tm,h⟩ := Finset.exists_min_image choices Finset.card nonempty
  have both : t ⊆ s ∧ Connected ends t := by simpa [choices] using tm
  refine ⟨t,both.1,both.2,?_⟩
  intro e he ce
  have me : t.erase e ∈ choices := by
    simp [choices,ce,(Finset.erase_subset _ _).trans both.1]
  have lt := h _ me
  rw [Finset.card_erase_of_mem he] at lt
  have pn : 0 < t.card := Finset.card_pos.mpr ⟨e,he⟩
  omega

/-- An edge threshold is feasible exactly when the subgraph of edges at
most the threshold connects all vertices. -/
theorem threshold_criterion {ends : E → V × V} {G : Finset E} (w : E → ℤ) (b : ℤ) :
    Connected ends (G.filter fun e => w e ≤ b) ↔
      ∃ s ⊆ G, Tree ends s ∧ ∀ e ∈ s, w e ≤ b := by
  constructor
  · intro h
    obtain ⟨s,sub,tree⟩ := connected_has_tree h
    exact ⟨s,fun e he => (Finset.mem_filter.mp (sub he)).1,tree,
      fun e he => (Finset.mem_filter.mp (sub he)).2⟩
  · rintro ⟨s,sub,tree,small⟩ x y
    exact (tree.1 x y).mono (fun e he => Finset.mem_filter.mpr ⟨sub he,small e he⟩)

/-- An MST meets every feasible bottleneck threshold, including when
weights tie. -/
theorem mst_bottleneck {ends : E → V × V} {G t : Finset E} {w : E → ℤ} {b : ℤ}
    (tt : Tree ends t) (opt : ∀ s ⊆ G, Tree ends s → t.sum w ≤ s.sum w)
    (tg : t ⊆ G) (feasible : Connected ends (G.filter fun e => w e ≤ b)) :
    ∀ e ∈ t, w e ≤ b := by
  classical
  intro e he
  by_contra! h
  let a := (ends e).1
  let z := (ends e).2
  let side := fun x => Reach ends (t.erase e) x a
  obtain ⟨vs,path,nd⟩ := (feasible a z).simple
  have nz : ¬side z := fun h => tree_edge_bridge tt he h.symm
  obtain ⟨f,hf,x,y,jf,ha,hy,_,_,_,_⟩ := path.crossing_bridge nd side (Reach.refl _ _ _) nz
  have fg := (Finset.mem_filter.mp hf).1
  have fw := (Finset.mem_filter.mp hf).2
  have ne : f ≠ e := fun eq => by rw [eq] at fw; omega
  have ft : f ∉ t := fun ht =>
    hy ((Reach.edge (Finset.mem_erase.mpr ⟨ne,ht⟩) jf.symm).trans ha)
  have sides : ∀ u, side u ∨ Reach ends (t.erase e) u z := by
    intro u
    have hu := tt.1 a u
    rw [← Finset.insert_erase he] at hu
    exact insert_side (.inl rfl) hu (.inl (Reach.refl _ _ _))
  have sw := swap_tree tt he ft jf (.inl rfl) ha ((sides y).resolve_left hy)
  have ssub : insert f (t.erase e) ⊆ G := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact fg
    · exact tg (Finset.mem_of_mem_erase hu)
  have ex := exchange_weight ft he w
  have min := opt _ ssub sw
  omega

namespace Problems

def feasibleThreshold (n : ℕ) (es : List Edge) (b : ℤ) : Bool :=
  connected n (es.filter fun e => e.weight ≤ b)

theorem feasibleThreshold_spec (n : ℕ) (es : List Edge) (b : ℤ) (bounds : Bounded n es) :
    feasibleThreshold n es b = true ↔
      ∀ a c : Fin n, Problems.Walk (es.filter fun e => e.weight ≤ b) a c :=
  connected_spec n _ (fun e he => bounds e (List.mem_filter.mp he).1)

/-- Direct threshold-search reference. A successful answer is the weight
of an input edge, and its filtered graph is connected. -/
def bottleneckValue (n : ℕ) (es : List Edge) : Option ℤ :=
  ((es.mergeSort fun a b => a.weight ≤ b.weight).find? fun e =>
    feasibleThreshold n es e.weight).map Edge.weight

theorem bottleneck_value_correct (n : ℕ) (es : List Edge) (b : ℤ)
    (result : bottleneckValue n es = some b) :
    feasibleThreshold n es b = true ∧ (∃ e ∈ es, e.weight = b) ∧
      ∀ e ∈ es, feasibleThreshold n es e.weight = true → b ≤ e.weight := by
  let ord := es.mergeSort fun a b => a.weight ≤ b.weight
  let feasible := fun e : Edge => feasibleThreshold n es e.weight
  have sorted : ord.Pairwise (fun a b => a.weight ≤ b.weight) := by
    simpa only [ord,decide_eq_true_eq] using List.sorted_mergeSort
      (le := fun (a b : Edge) => decide (a.weight ≤ b.weight))
      (fun a b c h₁ h₂ => by simpa using
        (of_decide_eq_true h₁).trans (of_decide_eq_true h₂))
      (fun a b => by simpa using le_total a.weight b.weight) es
  have perm : ord.Perm es := List.mergeSort_perm _ _
  cases hf : ord.find? feasible with
  | none =>
    change ((ord.find? feasible).map Edge.weight) = some b at result
    simp [hf] at result
  | some a =>
    have eq : a.weight = b := by
      change ((ord.find? feasible).map Edge.weight) = some b at result
      simpa [hf] using result
    obtain ⟨af,pre,post,shape,notPre⟩ := List.find?_eq_some_iff_append.mp hf
    refine ⟨eq ▸ af, ⟨a,perm.mem_iff.mp (List.mem_of_find?_eq_some hf),eq⟩,?_⟩
    intro e em ef
    have mem := perm.mem_iff.mpr em
    rw [shape] at mem sorted
    rcases List.mem_append.mp mem with hp | ht
    · have bad := notPre e hp
      simp [feasible,ef] at bad
    · rcases List.mem_cons.mp ht with he | he
      · rw [he,eq]
      · rw [← eq]
        exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ he

end Problems
end CLRS.SpanningTrees
