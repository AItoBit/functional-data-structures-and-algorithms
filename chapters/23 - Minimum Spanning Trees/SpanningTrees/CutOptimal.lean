import SpanningTrees.Cut
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

theorem tree_subset_eq {ends : E → V × V} {s t : Finset E}
    (ht : Tree ends t) (hs : Connected ends s) (sub : s ⊆ t) : s=t := by
  apply Finset.Subset.antisymm sub
  intro f hf
  by_contra nf
  apply ht.2 f hf
  intro x y
  exact (hs x y).mono (fun e h => Finset.mem_erase.mpr ⟨fun eq => nf (eq ▸ h), sub h⟩)

theorem spanning_tree_exists {ends : E → V × V} {G : Finset E}
    (hg : Connected ends G) : ∃ t ⊆ G, Tree ends t := by
  classical
  let ts := G.powerset.filter (Connected ends)
  have ex : ts.Nonempty := ⟨G,by simp [ts,hg]⟩
  obtain ⟨t,mt,least⟩ := ts.exists_min_image Finset.card ex
  have ⟨sub,conn⟩ := Finset.mem_filter.mp mt
  refine ⟨t,Finset.mem_powerset.mp sub,conn,?_⟩
  intro f hf hc
  have mem : t.erase f ∈ ts := by
    simp [ts,(Finset.erase_subset _ _).trans (Finset.mem_powerset.mp sub),hc]
  exact (not_lt_of_ge (least _ mem)) (Finset.card_erase_lt_of_mem hf)

theorem optimal_exists {ends : E → V × V} {w : E → ℤ} {G : Finset E}
    (hg : Connected ends G) : ∃ t, Optimal ends w G t := by
  classical
  let ts := G.powerset.filter (Tree ends)
  obtain ⟨u,ug,ut⟩ := spanning_tree_exists hg
  have ex : ts.Nonempty := ⟨u,by simp [ts,ug,ut]⟩
  obtain ⟨t,mem,least⟩ := ts.exists_min_image (weight w) ex
  have mt := Finset.mem_filter.mp mem
  exact ⟨t,Finset.mem_powerset.mp mt.1,mt.2,fun q qs qt =>
    least q (by simp [ts,qs,qt])⟩

/-- The fundamental cut according to reachability after erasing an edge. -/
def Fundamental (ends : E → V × V) (t : Finset E) (f : E) (x : V) : Prop :=
  Reach ends (t.erase f) x (ends f).1

theorem fundamental_cross {ends : E → V × V} {t : Finset E} {f : E}
    (ht : Tree ends t) (hf : f ∈ t) : Crosses ends (Fundamental ends t f) f := by
  exact .inl ⟨Reach.refl _ _ _, fun h => tree_edge_bridge ht hf h.symm⟩

theorem fundamental_respects {ends : E → V × V} {t : Finset E} {f : E} :
    Respects ends (Fundamental ends t f) (t.erase f) := by
  intro e m h
  have r : Reach ends (t.erase f) (ends e).1 (ends e).2 := Reach.edge m (.inl rfl)
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact b (r.symm.trans a)
  · exact a (r.trans b)

theorem fundamental_sides {ends : E → V × V} {t : Finset E} {f : E}
    (ht : Tree ends t) (hf : f ∈ t) (x : V) :
    Fundamental ends t f x ∨ Reach ends (t.erase f) x (ends f).2 := by
  have h := ht.1 (ends f).1 x
  have ht' : t = insert f (t.erase f) := (Finset.insert_erase hf).symm
  -- Rewrite only the edge set, leaving the endpoints unchanged.
  exact insert_side (.inl rfl) (ht' ▸ h) (.inl (Reach.refl _ _ _))

theorem fundamental_swap {ends : E → V × V} {t : Finset E} {f e : E} (ht : Tree ends t)
    (hf : f ∈ t) (he : e ∉ t) (h : Crosses ends (Fundamental ends t f) e) :
    Tree ends (insert e (t.erase f)) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact swap_tree ht hf he (.inl rfl) (.inl rfl) a ((fundamental_sides ht hf _).resolve_left b)
  · exact swap_tree ht hf he (.inr rfl) (.inl rfl) b ((fundamental_sides ht hf _).resolve_left a)

theorem weight_swap {w : E → ℤ} {t : Finset E} {f e : E} (hf : f ∈ t) (he : e ∉ t) :
    weight w (insert e (t.erase f)) = weight w t + w e - w f := by
  unfold weight
  rw [Finset.sum_insert (fun h => he (Finset.mem_of_mem_erase h))]
  have eq := Finset.sum_erase_add _ w hf
  omega

/-- Exercise 23.1-3: any MST edge is light on its fundamental cut. -/
theorem optimal_edge_light {ends : E → V × V} {w : E → ℤ} {G t : Finset E} {f : E}
    (opt : Optimal ends w G t) (hf : f ∈ t) : Light ends w G (Fundamental ends t f) f := by
  refine ⟨opt.1 hf,fundamental_cross opt.2.1 hf,?_⟩
  intro e he hx
  by_cases et : e ∈ t
  · by_cases ef : e = f
    · simp [ef]
    · exact (fundamental_respects (ends:=ends) e (Finset.mem_erase.mpr ⟨ef,et⟩) hx).elim
  · have tr := fundamental_swap opt.2.1 hf et hx
    have sub : insert e (t.erase f) ⊆ G :=
      Finset.insert_subset_iff.mpr ⟨he,(Finset.erase_subset _ _).trans opt.1⟩
    have le := opt.2.2 _ sub tr
    rw [weight_swap hf et] at le
    omega

/-- Exercise 23.1-1, with distinct endpoints as in a loopless graph. -/
theorem global_minimum_safe {ends : E → V × V} {w : E → ℤ} {G : Finset E} {e : E}
    (hg : Connected ends G) (mem : e ∈ G) (ne : (ends e).1 ≠ (ends e).2)
    (min : ∀ f ∈ G, w e ≤ w f) : ∃ t, Optimal ends w G t ∧ e ∈ t := by
  obtain ⟨t,ht⟩ := optimal_exists (w:=w) hg
  let side := fun x => x = (ends e).1
  have eq : Crosses ends side e := .inl ⟨rfl,Ne.symm ne⟩
  have l : Light ends w G side e := ⟨mem,eq,fun f hf _ => min f hf⟩
  obtain ⟨q,hq,sub⟩ := safe_cut ht (A:=∅) (by simp) (by simp [Respects]) l
  exact ⟨q,hq,sub (Finset.mem_insert_self _ _)⟩

/-- A light edge that is strictly lighter than every alternative on a cut
belongs to any optimum. -/
theorem unique_light_forced {ends : E → V × V} {w : E → ℤ} {G t : Finset E}
    {side : V → Prop} {e : E} (opt : Optimal ends w G t)
    (eg : e ∈ G) (xc : Crosses ends side e)
    (strict : ∀ f ∈ G, Crosses ends side f → f ≠ e → w e < w f) : e ∈ t := by
  by_contra en
  obtain ⟨f,ft,fx,tr⟩ := cut_exchange opt.2.1 en xc
  have ne : f ≠ e := fun h => en (h ▸ ft)
  have le := opt.2.2 _ (Finset.insert_subset_iff.mpr ⟨eg,(Finset.erase_subset _ _).trans opt.1⟩) tr
  rw [weight_swap ft en] at le
  have lt := strict f (opt.1 ft) fx ne
  omega

/-- Exercise 23.1-6, forward direction. Each edge of an optimum is forced
by the unique light edge condition applied to its own fundamental cut. -/
theorem unique_optimal_of_unique_cut_min {ends : E → V × V} {w : E → ℤ} {G t s : Finset E}
    (ht : Optimal ends w G t) (hs : Optimal ends w G s)
    (unique : ∀ side e f, Light ends w G side e → Light ends w G side f → e=f) :
    t=s := by
  apply tree_subset_eq hs.2.1 ht.2.1.1
  intro e et
  have light := optimal_edge_light ht et
  apply unique_light_forced hs light.1 light.2.1
  intro f fg fx ne
  have le := light.2.2 f fg fx
  by_contra hn
  have eq : w f = w e := by omega
  have lf : Light ends w G (Fundamental ends t e) f :=
    ⟨fg,fx,fun g hg hx => eq ▸ light.2.2 g hg hx⟩
  exact ne (unique _ _ _ lf light)

/-- Exercise 23.1-7, positive case. A redundant edge would strictly improve
the weight of a minimum connected spanning subgraph. -/
theorem min_connected_tree_of_positive {ends : E → V × V} {w : E → ℤ} {G t : Finset E}
    (sub : t ⊆ G) (conn : Connected ends t)
    (minimal : ∀ q ⊆ G, Connected ends q → weight w t ≤ weight w q)
    (pos : ∀ e ∈ G, 0 < w e) : Tree ends t := by
  refine ⟨conn,?_⟩
  intro e he hc
  have le := minimal (t.erase e) ((Finset.erase_subset _ _).trans sub) hc
  have hp := pos e (sub he)
  have eq := Finset.sum_erase_add _ w he
  unfold weight at le
  omega

/-- Exercise 23.1-10, without a positivity restriction on original weights. -/
theorem decrease_in_tree {ends : E → V × V} {w : E → ℤ} {G t : Finset E} {e : E}
    (opt : Optimal ends w G t) (et : e ∈ t) (k : ℤ) (hk : 0 ≤ k) :
    Optimal ends (fun f => if f=e then w f-k else w f) G t := by
  let v := fun f => if f=e then w f-k else w f
  have adjust (q : Finset E) : weight v q = weight w q - if e ∈ q then k else 0 := by
    unfold weight
    have h : ∀ f ∈ q, v f = w f - (if f=e then k else 0) := by
      intro f hf
      by_cases h : f=e <;> simp [v,h]
    rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  refine ⟨opt.1,opt.2.1,fun q qg qt => ?_⟩
  have le := opt.2.2 q qg qt
  change weight v t ≤ weight v q
  rw [adjust,adjust,if_pos et]
  split <;> omega

end CLRS.SpanningTrees
