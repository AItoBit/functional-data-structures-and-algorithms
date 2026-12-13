import SpanningTrees.CutOptimal
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Multiset.Sort

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

/-- Every path from one side of a cut to the other contains a crossing edge. -/
theorem reach_cross {ends : E → V × V} {s : Finset E} {side : V → Prop} {x y : V}
    (p : Reach ends s x y) (hx : side x) (hy : ¬ side y) : ∃ f ∈ s, Crosses ends side f := by
  obtain ⟨vs,w,nd⟩ := p.simple
  obtain ⟨f,hf,a,b,j,ha,hb,_⟩ := walk_cross w nd hx hy
  exact ⟨f,hf,crosses_with j ha hb⟩

/-- Exercise 23.1-5. A maximum-weight cycle edge is unnecessary.
The alternate path is expressed by reachability with only no-heavier
edges, omitting the selected edge. -/
theorem cycle_maximum_omittable {ends : E → V × V} {w : E → ℤ} {G : Finset E} {e : E}
    (hg : Connected ends G)
    (alternate : Reach ends ((G.erase e).filter (fun f => w f ≤ w e)) (ends e).1 (ends e).2) :
    ∃ t, Optimal ends w G t ∧ e ∉ t ∧ Optimal ends w (G.erase e) t := by
  obtain ⟨t,ht⟩ := optimal_exists (w:=w) hg
  by_cases et : e ∈ t
  · have ⟨inside,outside⟩ := fundamental_cross ht.2.1 et |>.resolve_right
      (fun h => h.1 (Reach.refl _ _ _))
    obtain ⟨f,fmem,fc⟩ := reach_cross (side:=Fundamental ends t e) alternate inside outside
    have ⟨fg,le⟩ := Finset.mem_filter.mp fmem
    have ⟨fe,fg⟩ := Finset.mem_erase.mp fg
    have nft : f ∉ t := fun hh =>
      fundamental_respects f (Finset.mem_erase.mpr ⟨fe,hh⟩) fc
    let s := insert f (t.erase e)
    have tr : Tree ends s := fundamental_swap ht.2.1 et nft fc
    have sub : s ⊆ G := Finset.insert_subset_iff.mpr ⟨fg,(Finset.erase_subset _ _).trans ht.1⟩
    have no : e ∉ s := by simp [s,Ne.symm fe]
    have cost : weight w s ≤ weight w t := by rw [weight_swap et nft]; omega
    have opt : Optimal ends w G s := ⟨sub,tr,fun q hq htree => cost.trans (ht.2.2 q hq htree)⟩
    exact ⟨s,opt,no,⟨fun g hg => Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ hg),sub hg⟩,tr,
      fun q hq htree => opt.2.2 q (hq.trans (Finset.erase_subset _ _)) htree⟩⟩
  · exact ⟨t,ht,et,⟨fun g hg => Finset.mem_erase.mpr ⟨fun eq => et (eq ▸ hg),ht.1 hg⟩,ht.2.1,
      fun q hq htree => ht.2.2 q (hq.trans (Finset.erase_subset _ _)) htree⟩⟩

theorem optimal_exchange_of_fundamental_light {ends : E → V × V} {w : E → ℤ} {G s t : Finset E} {f : E}
    (subS : s ⊆ G) (treeS : Tree ends s) (ht : Optimal ends w G t) (fs : f ∈ s) (ft : f ∉ t)
    (light : Light ends w G (Fundamental ends s f) f) :
    ∃ g ∈ t, g ∉ s ∧ w f = w g ∧ Optimal ends w G (insert f (t.erase g)) := by
  have work (x y : V) (je : Joins ends f x y)
      (hx : Fundamental ends s f x) (hy : ¬ Fundamental ends s f y) :
      ∃ g ∈ t, g ∉ s ∧ w f = w g ∧ Optimal ends w G (insert f (t.erase g)) := by
    obtain ⟨vs,p,nd⟩ := (ht.2.1.1 x y).simple
    obtain ⟨g,gt,a,b,jg,ha,hb,_,_,hp,hq⟩ := walk_cross p nd hx hy
    have cross := crosses_with jg ha hb
    have gs : g ∉ s := fun gss =>
      (fundamental_respects (f:=f) g (Finset.mem_erase.mpr ⟨fun eq => ft (eq ▸ gt),gss⟩) cross)
    let t' := insert f (t.erase g)
    have tr : Tree ends t' := swap_tree ht.2.1 gt ft je jg hp hq
    have sub : t' ⊆ G := Finset.insert_subset_iff.mpr ⟨subS fs,(Finset.erase_subset _ _).trans ht.1⟩
    have le := ht.2.2 _ sub tr
    have eqw : weight w t' = weight w t + w f - w g := weight_swap gt ft
    have rev := light.2.2 g (ht.1 gt) cross
    have eq : w f = w g := by omega
    have same : weight w t' = weight w t := by omega
    exact ⟨g,gt,gs,eq,⟨sub,tr,fun q hq tree => same ▸ ht.2.2 q hq tree⟩⟩
  have ⟨a,b⟩ := fundamental_cross treeS fs |>.resolve_right
    (fun h => h.1 (Reach.refl _ _ _))
  exact work _ _ (.inl rfl) a b

theorem optimal_exchange_towards {ends : E → V × V} {w : E → ℤ} {G s t : Finset E} {f : E}
    (hs : Optimal ends w G s) (ht : Optimal ends w G t) (fs : f ∈ s) (ft : f ∉ t) :
    ∃ g ∈ t, g ∉ s ∧ w f = w g ∧ Optimal ends w G (insert f (t.erase g)) :=
  optimal_exchange_of_fundamental_light hs.1 hs.2.1 ht fs ft (optimal_edge_light hs fs)

def weightBag (w : E → ℤ) (s : Finset E) : Multiset ℤ := s.val.map w

theorem weightBag_insert {w : E → ℤ} {t : Finset E} {e : E} (he : e ∉ t) :
    weightBag w (insert e t) = w e ::ₘ weightBag w t := by
  rw [← Finset.cons_eq_insert _ _ he]
  simp only [weightBag,Finset.cons_val,Multiset.map_cons]

theorem weightBag_swap_eq {w : E → ℤ} {t : Finset E} {f e : E} (hf : f ∈ t) (he : e ∉ t)
    (eq : w f = w e) : weightBag w (insert e (t.erase f)) = weightBag w t := by
  have e' : e ∉ t.erase f := fun h => he (Finset.mem_of_mem_erase h)
  have f' : f ∉ t.erase f := by simp
  rw [weightBag_insert e', ← eq, ← weightBag_insert f', Finset.insert_erase hf]

/-- Exercise 23.1-8. All optimal trees have the same weight multiset.
Consequently sorting their weights gives the same list. -/
theorem optimal_weightBag_eq {ends : E → V × V} {w : E → ℤ} {G s t : Finset E}
    (hs : Optimal ends w G s) (ht : Optimal ends w G t) :
    weightBag w t = weightBag w s := by
  if sub : s ⊆ t then
    rw [tree_subset_eq ht.2.1 hs.2.1.1 sub]
  else
    have ex : ∃ f ∈ s, f ∉ t := by
      classical
      by_contra nf
      push_neg at nf
      exact sub (fun f hf => nf f hf)
    obtain ⟨f,fs,ft⟩ := ex
    obtain ⟨g,gt,gs,eq,hop⟩ := optimal_exchange_towards hs ht fs ft
    let t' := insert f (t.erase g)
    have bag : weightBag w t' = weightBag w t := weightBag_swap_eq gt ft eq.symm
    rw [← bag]
    exact optimal_weightBag_eq hs hop
termination_by (t \ s).card
decreasing_by
  have iden : t' \ s = (t \ s).erase g := by
    ext x
    simp only [t',Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨rfl|⟨hn,hm⟩,hs⟩
      · exact (hs fs).elim
      · exact ⟨hn,hm,hs⟩
    · exact fun ⟨hn,hm,hs⟩ => ⟨.inr ⟨hn,hm⟩,hs⟩
  rw [iden]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨gt,gs⟩)

theorem optimal_sorted_weights_eq {ends : E → V × V} {w : E → ℤ} {G s t : Finset E}
    (hs : Optimal ends w G s) (ht : Optimal ends w G t) :
    (weightBag w t).sort (· ≤ ·) = (weightBag w s).sort (· ≤ ·) :=
  congrArg (fun bag => bag.sort (· ≤ ·)) (optimal_weightBag_eq hs ht)

end CLRS.SpanningTrees
