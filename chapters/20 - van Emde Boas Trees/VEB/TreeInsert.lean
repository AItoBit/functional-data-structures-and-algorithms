import VEB.TreeInvariant

namespace CLRS.VEB.VanEmdeBoas

theorem minmax_keys (a x z : ℕ) :
    z = min a x ∨ z = max a x ↔ z = x ∨ z = a := by
  by_cases h : a ≤ x
  · simp [Nat.min_eq_left h,Nat.max_eq_right h,or_comm]
  · simp [Nat.min_eq_right (Nat.le_of_not_ge h),Nat.max_eq_left (Nat.le_of_not_ge h)]

theorem pair_index_eq (w y z : ℕ) :
    high w z = high w y ∧ low w z = low w y ↔ z = y := by
  constructor
  · rintro ⟨a,b⟩
    rw [← index_high_low w z, a,b,index_high_low]
  · intro h
    simp [h]

theorem key_of_cluster (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (h : 1 < w) (i j : ℕ) (bound : j < base w)
    (hj : Key (lowWidth w) (cluster ts i) j) : Key w (.node a b s ts) (index w i j) := by
  rw [key_node,if_pos h,high_index w i j bound,low_index w i j bound]
  exact .inr hj

theorem present_min (w : ℕ) (t : Tree) (j : ℕ) (p : Key w t j) : (minimum t).isSome := by
  cases t with
  | empty => exact (key_empty w j p).elim
  | node => rfl

theorem insert_expand (w a b x : ℕ) (s s' c : Tree) (ts : List (ℕ × Tree))
    (hw : 1 < w) (hx : x < 2^w) (old : Valid w (.node a b s ts))
    (fresh : ¬Key w (.node a b s ts) x)
    (cv : Valid (lowWidth w) c)
    (ck : ∀ l, Key (lowWidth w) c l ↔
      l = low w (max a x) ∨ Key (lowWidth w) (cluster ts (high w (max a x))) l)
    (sv : Valid (highWidth w) s')
    (sk : ∀ i, Key (highWidth w) s' i ↔ i = high w (max a x) ∨ Key (highWidth w) s i) :
    let t' := Tree.node (min a x) (max b x) s' (setCluster ts (high w (max a x)) c)
    Valid w t' ∧ ∀ z, Key w t' z ↔ z = x ∨ Key w (.node a b s ts) z := by
  dsimp only
  let y := max a x
  let i := high w y
  let j := low w y
  let ts' := setCluster ts i c
  let new := Tree.node (min a x) (max b x) s' ts'
  change Valid w new ∧ ∀ z, Key w new z ↔ _
  have ext := local_extrema w a b s ts old
  have inv := valid_clusters w a b s ts hw old
  have children := valid_children w a b s ts hw old
  have yb : y < 2^w := Nat.max_lt.mpr ⟨ext.1.trans_lt ext.2.1,hx⟩
  have ane : a ≠ x := fun e => fresh ((key_node ..).mpr (.inl e.symm))
  have greater : min a x < y := by
    by_cases h : a ≤ x
    · simpa [y,Nat.min_eq_left h,Nat.max_eq_right h] using lt_of_le_of_ne h ane
    · have h' := Nat.lt_of_not_ge h
      simp only [y,Nat.min_eq_right h'.le,Nat.max_eq_left h'.le]
      exact h'
  have ch (h l : ℕ) : Key (lowWidth w) (cluster ts' h) l ↔
      (h = i ∧ l = j) ∨ Key (lowWidth w) (cluster ts h) l := by
    dsimp [ts']
    rw [cluster_set]
    by_cases e : i = h
    · subst h
      simpa only [if_pos rfl,true_and] using ck l
    · have e' : h ≠ i := Ne.symm e
      simp [e,e']
  have keys (z : ℕ) : Key w new z ↔ z = x ∨ Key w (.node a b s ts) z := by
    change Key w (.node (min a x) (max b x) s' ts') z ↔ _
    rw [key_node,key_node,if_pos hw,if_pos hw,ch]
    change (z = min a x ∨ (high w z = high w y ∧ low w z = low w y) ∨ _) ↔ _
    rw [pair_index_eq,← or_assoc]
    simp only [y,minmax_keys,or_assoc]
  refine ⟨?_,keys⟩
  change Valid w (.node (min a x) (max b x) s' ts')
  rw [Valid,dif_pos hw]
  refine ⟨⟨?_,Nat.max_lt.mpr ⟨ext.2.1,hx⟩,?_,?_,?_⟩,sv,?_⟩
  · exact (min_le_left _ _).trans (ext.1.trans (le_max_left _ _))
  · apply (keys _).mpr
    by_cases h : b ≤ x
    · exact .inl (max_eq_right h)
    · rw [max_eq_left (le_of_not_ge h)]
      exact .inr ext.2.2.1
  · intro z hz
    rcases (keys z).mp hz with rfl | hz
    · exact ⟨min_le_right _ _,le_max_right _ _⟩
    · have g := ext.2.2.2 z hz
      exact ⟨(min_le_left _ _).trans g.1,g.2.trans (le_max_left _ _)⟩
  · intro _
    refine ⟨?_,?_⟩
    · intro k l hl
      rcases (ch k l).mp hl with ⟨rfl,rfl⟩ | before
      · exact ⟨high_lt _ _ yb,low_lt_base _ _,by simpa [i,j,index_high_low] using greater⟩
      · obtain ⟨kb,lb,ab⟩ := inv.1 k l before
        exact ⟨kb,lb,(min_le_left _ _).trans_lt ab⟩
    · intro k
      rw [sk]
      change (k = i ∨ _) ↔ (minimum (cluster (setCluster ts i c) k)).isSome
      rw [cluster_set]
      by_cases e : i = k
      · subst k
        simp only [if_true,true_or,iff_true]
        exact (iff_true_intro (present_min _ _ j ((ck j).mpr (.inl rfl)))).symm
      · simp [e,Ne.symm e,inv.2]
  · intro k
    change Valid _ (cluster (setCluster ts i c) k)
    rw [cluster_set]
    split
    · exact cv
    · exact children.2 k

theorem insert_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t)
    (bnd : x < 2^w) (fresh : ¬Key w t x) :
    Valid w (insert w t x) ∧ ∀ z, Key w (insert w t x) z ↔ z = x ∨ Key w t z := by
  cases t with
  | empty =>
    rw [insert]
    exact ⟨valid_singleton w x bnd,by simp [key_singleton,key_empty]⟩
  | node a b s ts =>
    have ext := local_extrema w a b s ts v
    rw [insert]
    by_cases hw : 1 < w
    · rw [dif_pos hw]
      let y := max a x
      let i := high w y
      let j := low w y
      have hy : y < 2^w := Nat.max_lt.mpr ⟨ext.1.trans_lt ext.2.1,bnd⟩
      have vchild := valid_children w a b s ts hw v
      have inv := valid_clusters w a b s ts hw v
      have jfresh : ¬Key (lowWidth w) (cluster ts i) j := by
        intro q
        have g := inv.1 _ _ q
        have ay : a < y := by simpa [i,j,index_high_low] using g.2.2
        have hax : a < x := by dsimp [y] at ay; omega
        have yx : y = x := max_eq_right hax.le
        apply fresh
        simpa [i,j,index_high_low,yx] using key_of_cluster w a b s ts hw i j (low_lt_base w y) q
      cases hc : cluster ts i with
      | empty =>
        have sfresh : ¬Key (highWidth w) s i := by
          rw [inv.2,hc]
          decide
        obtain ⟨sv,sk⟩ := insert_correct (highWidth w) s i vchild.1 (high_lt _ _ hy) sfresh
        have cv : Valid (lowWidth w) (singleton j) := valid_singleton _ _ (low_lt_base w y)
        have ck (l : ℕ) : Key (lowWidth w) (singleton j) l ↔ l = j ∨ Key (lowWidth w) (cluster ts i) l := by
          simp [hc,key_singleton,key_empty]
        have hc' : cluster ts (high w (max a x)) = .empty := hc
        simpa only [hc'] using insert_expand w a b x s _ _ ts hw bnd v fresh cv ck sv sk
      | node c d sum cls =>
        have still : Key (highWidth w) s i := by rw [inv.2,hc]; rfl
        obtain ⟨cv,ck⟩ := insert_correct (lowWidth w) (cluster ts i) j (vchild.2 i) (low_lt_base w y) jfresh
        have sk (k : ℕ) : Key (highWidth w) s k ↔ k = i ∨ Key (highWidth w) s k :=
          ⟨.inr, fun h => h.elim (fun h => h ▸ still) id⟩
        have done := insert_expand w a b x s s _ ts hw bnd v fresh cv ck vchild.1 sk
        have hc' : cluster ts (high w (max a x)) = .node c d sum cls := hc
        simpa only [hc',hc] using done
    · rw [dif_neg hw]
      have ba : b = a := by
        have q : x ≠ a ∧ x ≠ b := by
          constructor <;> intro e <;> exact fresh ((key_node ..).mpr (by simp [hw,e]))
        have d : 2^w ≤ 2 := by
          calc
            2^w ≤ 2^1 := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hw)
            _ = 2 := rfl
        omega
      subst b
      have keys (z : ℕ) : Key w (.node (min a x) (max a x) .empty []) z ↔ z = x ∨ Key w (.node a a s ts) z := by
        rw [key_node,key_node,if_neg hw,if_neg hw,minmax_keys]
        simp
      refine ⟨?_, keys⟩
      rw [Valid,dif_neg hw]
      refine ⟨⟨?_,Nat.max_lt.mpr ⟨ext.2.1,bnd⟩,?_,?_,fun h => (hw h).elim⟩,trivial⟩
      · exact (min_le_left _ _).trans (le_max_left _ _)
      · exact (key_node ..).mpr (by simp [hw])
      · intro z hz
        rw [key_node,if_neg hw] at hz
        rcases hz with rfl | rfl
        · exact ⟨le_rfl,(min_le_left _ _).trans (le_max_left _ _)⟩
        · exact ⟨(min_le_left _ _).trans (le_max_left _ _),le_rfl⟩
termination_by w
decreasing_by all_goals first | exact lowWidth_lt hw | exact highWidth_lt hw

end CLRS.VEB.VanEmdeBoas
