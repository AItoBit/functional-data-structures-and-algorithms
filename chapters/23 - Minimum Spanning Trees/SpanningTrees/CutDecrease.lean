import SpanningTrees.CutCharacterization

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

theorem split_is_fundamental_cross {ends : E → V × V} {t : Finset E} {f e : E} {a b x y : V}
    (ht : Tree ends t) (hf : f ∈ t) (jf : Joins ends f a b) (je : Joins ends e x y)
    (hx : Reach ends (t.erase f) x a) (hy : Reach ends (t.erase f) y b) :
    Crosses ends (Fundamental ends t f) e := by
  rcases jf with jf|jf
  · have yes : Fundamental ends t f x := by unfold Fundamental; rwa [jf]
    have no : ¬ Fundamental ends t f y := by
      intro h
      apply tree_edge_bridge ht hf
      unfold Fundamental at h
      rw [jf] at h ⊢
      exact h.symm.trans hy
    exact crosses_with je yes no
  · have yes : Fundamental ends t f y := by unfold Fundamental; rwa [jf]
    have no : ¬ Fundamental ends t f x := by
      intro h
      apply tree_edge_bridge ht hf
      unfold Fundamental at h
      rw [jf] at h ⊢
      exact h.symm.trans hx
    exact crosses_with je.symm yes no

theorem crossing_path_fundamental {ends : E → V × V} {t : Finset E} {e : E}
    {side : V → Prop} (ht : Tree ends t) (cut : Crosses ends side e) :
    ∃ f ∈ t, Crosses ends side f ∧ Crosses ends (Fundamental ends t f) e := by
  have work (x y : V) (je : Joins ends e x y) (hx : side x) (hy : ¬ side y) :
      ∃ f ∈ t, Crosses ends side f ∧ Crosses ends (Fundamental ends t f) e := by
    obtain ⟨vs,p,nd⟩ := (ht.1 x y).simple
    obtain ⟨f,hm,a,b,j,ha,hb,_,_,hp,hq⟩ := walk_cross p nd hx hy
    exact ⟨f,hm,crosses_with j ha hb,split_is_fundamental_cross ht hm j je hp hq⟩
  rcases cut with ⟨a,b⟩|⟨a,b⟩
  · exact work _ _ (.inl rfl) a b
  · exact work _ _ (.inr rfl) b a

/-- Among edges on the tree path joining distinct endpoints, choose one of
maximum weight. The predicate uses fundamental cuts to specify that path
without choosing a particular vertex ordering. -/
theorem heaviest_on_path_exists {ends : E → V × V} {w : E → ℤ} {t : Finset E} {e : E}
    (tree : Tree ends t) (ne : (ends e).1 ≠ (ends e).2) :
    ∃ f ∈ t, Crosses ends (Fundamental ends t f) e ∧
      ∀ g ∈ t, Crosses ends (Fundamental ends t g) e → w g ≤ w f := by
  classical
  have cut : Crosses ends (fun x => x = (ends e).1) e := .inl ⟨rfl,Ne.symm ne⟩
  obtain ⟨g,gt,_,gc⟩ := crossing_path_fundamental tree cut
  let allowed := t.filter (fun f => Crosses ends (Fundamental ends t f) e)
  have ex : allowed.Nonempty := ⟨g,Finset.mem_filter.mpr ⟨gt,gc⟩⟩
  obtain ⟨f,fmem,h⟩ := allowed.exists_max_image w ex
  have ⟨ft,fc⟩ := Finset.mem_filter.mp fmem
  exact ⟨f,ft,fc,fun a m cut => h a (Finset.mem_filter.mpr ⟨m,cut⟩)⟩

/-- Exercise 23.1-11: decrease a non-tree edge. Keep the optimum if its
new weight is no smaller than the heaviest path edge. Otherwise swap
that heaviest edge out. -/
theorem decrease_outside_tree {ends : E → V × V} {w : E → ℤ} {G t : Finset E} {e f : E}
    (opt : Optimal ends w G t) (eg : e ∈ G) (et : e ∉ t) (ft : f ∈ t)
    (cross : Crosses ends (Fundamental ends t f) e)
    (max : ∀ g ∈ t, Crosses ends (Fundamental ends t g) e → w g ≤ w f)
    (k : ℤ) (_hk : k ≤ w e) :
    Optimal ends (fun g => if g=e then k else w g) G
      (if k < w f then insert e (t.erase f) else t) := by
  let v : E → ℤ := fun g => if g=e then k else w g
  have upd (q : Finset E) : weight v q = weight w q - if e ∈ q then w e-k else 0 := by
    unfold weight
    have h : ∀ g ∈ q, v g = w g - (if g=e then w e-k else 0) := by
      intro g _
      by_cases he : g=e <;> simp [v,he]
    rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  let best := insert e (t.erase f)
  have bs : best ⊆ G := Finset.insert_subset_iff.mpr ⟨eg,(Finset.erase_subset _ _).trans opt.1⟩
  have bt : Tree ends best := fundamental_swap opt.2.1 ft et cross
  have bw : weight v best = weight w t + k - w f := by
    have h := weight_swap (w:=w) ft et
    have bestmem : e ∈ best := Finset.mem_insert_self _ _
    rw [upd,if_pos bestmem]
    change weight w best = _ at h
    omega
  have tw : weight v t = weight w t := by rw [upd,if_neg et,sub_zero]
  have bound (q : Finset E) (qsub : q ⊆ G) (qt : Tree ends q) :
      (if e ∈ q then weight w t + k - w f else weight w t) ≤ weight v q := by
    by_cases h : e ∈ q
    · obtain ⟨g,gt,gc,ge⟩ := crossing_path_fundamental opt.2.1 (fundamental_cross qt h)
      have nq : g ∉ q := fun hg =>
        fundamental_respects (f:=e) g
          (Finset.mem_erase.mpr ⟨fun eq => et (eq ▸ gt),hg⟩) gc
      have ex := fundamental_swap qt h nq gc
      have sub : insert g (q.erase e) ⊆ G :=
        Finset.insert_subset_iff.mpr ⟨opt.1 gt,(Finset.erase_subset _ _).trans qsub⟩
      have le := opt.2.2 _ sub ex
      rw [weight_swap h nq] at le
      have maxle := max g gt ge
      rw [if_pos h,upd,if_pos h]
      omega
    · rw [if_neg h,upd,if_neg h,sub_zero]
      exact opt.2.2 q qsub qt
  have eq : v = (fun g => if g=e then k else w g) := rfl
  rw [← eq]
  split
  · rename_i h
    refine ⟨bs,bt,fun q sub qt => ?_⟩
    rw [bw]
    have le := bound q sub qt
    split at le <;> omega
  · rename_i h
    refine ⟨opt.1,opt.2.1,fun q sub qt => ?_⟩
    rw [tw]
    have le := bound q sub qt
    split at le <;> omega

end CLRS.SpanningTrees
