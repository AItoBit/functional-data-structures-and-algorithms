import SpanningTrees.Kruskal

namespace CLRS.SpanningTrees

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Sort first by edge weight and then put edges of the specified optimum
first within a weight class. Integral weights permit the weighted encoding. -/
def tieScore (w : E → ℤ) (target : Finset E) (e : E) : ℤ :=
  2 * w e + if e ∈ target then 0 else 1

omit [DecidableEq V] in
theorem tieScore_le_weight_le (w : E → ℤ) (target : Finset E) (a b : E)
    (h : tieScore w target a ≤ tieScore w target b) : w a ≤ w b := by
  unfold tieScore at h
  split at h <;> split at h <;> omega

theorem kruskalScan_tie_prefers (ends : E → V × V) (w : E → ℤ) (G T : Finset E)
    (edges : List E) (s : KruskalState V E)
    (labels : LabelsCorrect ends s)
    (opt : Optimal ends w G T)
    (sorted : edges.Pairwise (fun a b => tieScore w T a ≤ tieScore w T b))
    (inG : ∀ e ∈ edges, e ∈ G)
    (cover : ∀ e ∈ G, e ∈ edges ∨ Reach ends s.selected (ends e).1 (ends e).2)
    (chosen : s.selected ⊆ T) :
    (kruskalScan ends edges s).selected ⊆ T := by
  induction edges generalizing s with
  | nil => exact chosen
  | cons e edges ih =>
    let s' := kruskalStep ends s e
    have hc : ∀ f ∈ G, f ∈ edges ∨ Reach ends s'.selected (ends f).1 (ends f).2 := by
      intro f hf
      rcases cover f hf with fm|hr
      · rcases List.mem_cons.mp fm with fe|fm
        · subst f
          exact Or.inr (kruskalStep_joins ends s e labels)
        · exact Or.inl fm
      · exact Or.inr (hr.mono (kruskalStep_preserves ends s e))
    apply ih s' (labels_step ends s e labels) sorted.tail
      (fun f hf => inG f (List.mem_cons_of_mem _ hf)) hc
    by_cases h : s.labels (ends e).1 = s.labels (ends e).2
    · simpa [s',kruskalStep,h] using chosen
    · suffices e ∈ T by
        simpa [s',kruskalStep,h] using (Finset.insert_subset_iff.mpr ⟨this,chosen⟩ :
          insert e s.selected ⊆ T)
      by_contra he
      let side : V → Prop := fun v => s.labels v = s.labels (ends e).1
      have crossing : Crosses ends side e := Or.inl ⟨rfl,Ne.symm h⟩
      obtain ⟨f,hm,hf,tree⟩ := cut_exchange opt.2.1 he crossing
      have fG : f ∈ G := opt.1 hm
      have eG : e ∈ G := inG e (by simp)
      have candidateSub : insert e (T.erase f) ⊆ G :=
        Finset.insert_subset_iff.mpr ⟨eG,(Finset.erase_subset _ _).trans opt.1⟩
      have wt := opt.2.2 _ candidateSub tree
      rw [weight_swap hm he] at wt
      have lower : tieScore w T f < tieScore w T e := by
        simp [tieScore,hm,he]
        omega
      rcases cover f fG with mem|hr
      · rcases List.mem_cons.mp mem with rfl|mf
        · exact he hm
        · exact (not_lt_of_ge ((List.pairwise_cons.mp sorted).1 _ mf)) lower
      · have eq := (labels _ _).mpr hr
        exact hf.elim (fun ⟨a,b⟩ => b (eq.symm.trans a)) (fun ⟨a,b⟩ => a (eq.trans b))

/-- Exercise 23.2-1. Every MST can be obtained from Kruskal by a valid
nondecreasing weight order, breaking ties in favor of its own edges. -/
theorem kruskal_all_optima (ends : E → V × V) (w : E → ℤ) (edges : List E) (target : Finset E)
    (opt : Optimal ends w edges.toFinset target) :
    ∃ order : List E, order.Perm edges ∧
      order.Pairwise (fun a b => w a ≤ w b) ∧
      (kruskalScan ends order KruskalState.start).selected = target := by
  let order := sortedEdges (tieScore w target) edges
  have hp := sortedEdges_perm (tieScore w target) edges
  have hs := sortedEdges_sorted (tieScore w target) edges
  have sub := kruskalScan_tie_prefers ends w edges.toFinset target order KruskalState.start
    (labels_start ends) opt hs
    (fun e he => List.mem_toFinset.mpr (hp.subset he))
    (fun e he => Or.inl (hp.symm.subset (List.mem_toFinset.mp he)))
    (Finset.empty_subset _)
  have hc : Connected ends (kruskalScan ends order KruskalState.start).selected := by
    intro x y
    apply ((opt.2.1.1 x y).mono opt.1).replace
    intro e he
    exact (kruskalScan_correctReach ends _ KruskalState.start (labels_start ends)).2.2 e
      (hp.symm.subset (List.mem_toFinset.mp he))
  exact ⟨order,hp,hs.imp (tieScore_le_weight_le w target _ _),tree_subset_eq opt.2.1 hc sub⟩

end CLRS.SpanningTrees
