import SpanningTrees.CutOptimal
import Mathlib.Algebra.Order.Group.Defs

namespace CLRS.SpanningTrees.OrderedWeights

variable {E V W : Type*} [DecidableEq E] [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

def weight (w : E → W) (s : Finset E) : W := ∑ e ∈ s, w e

def Optimal (ends : E → V × V) (w : E → W) (G t : Finset E) : Prop :=
  t ⊆ G ∧ Tree ends t ∧ ∀ q ⊆ G, Tree ends q → weight w t ≤ weight w q

def Light (ends : E → V × V) (w : E → W) (G : Finset E) (side : V → Prop) (e : E) : Prop :=
  e ∈ G ∧ Crosses ends side e ∧ ∀ f ∈ G, Crosses ends side f → w e ≤ w f

def Safe (ends : E → V × V) (w : E → W) (G A : Finset E) (e : E) : Prop :=
  ∃ t, Optimal ends w G t ∧ insert e A ⊆ t

omit [IsOrderedAddMonoid W] in
theorem optimal_exists {ends : E → V × V} {w : E → W} {G : Finset E}
    (h : Connected ends G) : ∃ t, Optimal ends w G t := by
  classical
  obtain ⟨t,tg,tree⟩ := spanning_tree_exists h
  let ts := G.powerset.filter (Tree ends)
  have ex : ts.Nonempty := ⟨t,by simp [ts,tg,tree]⟩
  obtain ⟨s,mem,min⟩ := ts.exists_min_image (weight w) ex
  have ⟨sg,st⟩ := Finset.mem_filter.mp mem
  exact ⟨s,Finset.mem_powerset.mp sg,st,fun q hq htree => min q (by simp [ts,hq,htree])⟩

/-- The cut theorem for any linearly ordered additive commutative group,
in particular real-valued weights. -/
theorem safe_cut {ends : E → V × V} {w : E → W} {G A T : Finset E} {side : V → Prop}
    {e : E} (opt : Optimal ends w G T) (part : A ⊆ T)
    (respect : Respects ends side A) (light : Light ends w G side e) :
    Safe ends w G A e := by
  obtain ⟨eg,ex,least⟩ := light
  by_cases et : e ∈ T
  · exact ⟨T,opt,Finset.insert_subset_iff.mpr ⟨et,part⟩⟩
  obtain ⟨f,ft,fx,t⟩ := cut_exchange opt.2.1 et ex
  have fw := least f (opt.1 ft) fx
  have sub : insert e (T.erase f) ⊆ G :=
    Finset.insert_subset_iff.mpr ⟨eg,(Finset.erase_subset _ _).trans opt.1⟩
  have en : e ∉ T.erase f := fun h => et (Finset.mem_of_mem_erase h)
  have cost : weight w (insert e (T.erase f)) ≤ weight w T := by
    unfold weight
    rw [Finset.sum_insert en, ← Finset.sum_erase_add T w ft,add_comm]
    exact add_le_add_left fw _
  refine ⟨_,⟨sub,t,fun q hq htree => cost.trans (opt.2.2 q hq htree)⟩,?_⟩
  apply Finset.insert_subset_iff.mpr
  refine ⟨Finset.mem_insert_self _ _,?_⟩
  intro g ga
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨fun h => respect g ga (h.symm ▸ fx),part ga⟩)

theorem safe_component {ends : E → V × V} {w : E → W} {G A T : Finset E}
    {e : E} (root : V) (opt : Optimal ends w G T) (part : A ⊆ T)
    (light : Light ends w G (Reach ends A root) e) : Safe ends w G A e := by
  apply safe_cut opt part _ light
  intro f hf cross
  have p : Reach ends A (ends f).1 (ends f).2 := Reach.edge hf (.inl rfl)
  rcases cross with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact hr (hl.trans p)
  · exact hl (hr.trans p.symm)

end CLRS.SpanningTrees.OrderedWeights
