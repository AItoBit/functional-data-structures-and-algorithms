import VEB.TreePredecessor

namespace CLRS.VEB.VanEmdeBoas

def clustered (w : ℕ) (ts : List (ℕ × Tree)) (x : ℕ) : Prop :=
  Key (lowWidth w) (cluster ts (high w x)) (low w x)

theorem clustered_index (w i l : ℕ) (ts : List (ℕ × Tree)) (b : l < base w) :
    clustered w ts (index w i l) ↔ Key (lowWidth w) (cluster ts i) l := by
  simp [clustered,high_index w i l b,low_index w i l b]

theorem clustered_node (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (hw : 1 < w) (x : ℕ) :
    Key w (.node a b s ts) x ↔ x = a ∨ clustered w ts x := by
  rw [key_node,if_pos hw]
  rfl

theorem clustered_lt (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (hw : 1 < w) (v : Valid w (.node a b s ts)) (x : ℕ) (hx : clustered w ts x) :
    a < x := by
  have p := (valid_clusters w a b s ts hw v).1 _ _ hx
  simpa only [index_high_low] using p.2.2

theorem empty_of_no_key (w : ℕ) (t : Tree) (h : ∀ x, ¬Key w t x) : t = .empty := by
  cases t with
  | empty => rfl
  | node a b s ts => exact ((h a) ((key_node ..).mpr (.inl rfl))).elim

theorem nonempty_of_key (w : ℕ) (t : Tree) (x : ℕ) (h : Key w t x) : t ≠ .empty :=
  fun eq => key_empty w x (eq ▸ h)

theorem summary_child_min (w : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (hm : ∀ i, Key (highWidth w) s i ↔ (minimum (cluster ts i)).isSome)
    (j : ℕ) (hi : Key (highWidth w) s j) : ∃ k, minimum (cluster ts j) = some k := by
  have h := (hm j).mp hi
  cases eq : minimum (cluster ts j) with
  | none => simp [eq] at h
  | some k => exact ⟨k,rfl⟩

theorem summary_child_max (w : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (hm : ∀ i, Key (highWidth w) s i ↔ (minimum (cluster ts i)).isSome)
    (j : ℕ) (hi : Key (highWidth w) s j) : ∃ k, maximum (cluster ts j) = some k := by
  obtain ⟨k,h⟩ := summary_child_min w s ts hm j hi
  cases ec : cluster ts j with
  | empty => simp [ec,minimum] at h
  | node a b s ts => exact ⟨b,by simp [ec,maximum]⟩

theorem min_cluster_pick (w : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (sv : Valid (highWidth w) s) (cv : ∀ i, Valid (lowWidth w) (cluster ts i))
    (hm : ∀ i, Key (highWidth w) s i ↔ (minimum (cluster ts i)).isSome)
    (existsKey : ∃ y, clustered w ts y) :
    ∃ r, ((minimum s).bind fun i => (minimum (cluster ts i)).map (index w i)) = some r ∧
      clustered w ts r ∧ ∀ z, clustered w ts z → r ≤ z := by
  obtain ⟨z,kz⟩ := existsKey
  have irep := (hm _).mpr (present_min _ _ _ kz)
  obtain ⟨i,hi⟩ := key_of_option _ _ _ irep
  obtain ⟨ik,imin⟩ := (minimum_spec _ _ sv i).mp hi
  obtain ⟨j,hj⟩ := summary_child_min w s ts hm i ik
  obtain ⟨jk,jmin⟩ := (minimum_spec _ _ (cv i) j).mp hj
  have jb := bounded _ _ (cv i) _ jk
  refine ⟨index w i j,by simp [hi,hj],(clustered_index w i j ts jb).mpr jk,?_⟩
  intro z hz
  have sh := (hm _).mpr (present_min _ _ _ hz)
  rcases Nat.eq_or_lt_of_le (imin _ sh) with h | h
  · have hl := jmin (low w z) (h ▸ hz)
    have g := (index_compare_le w i j (low w z)).mpr hl
    rw [h,index_high_low] at g
    simpa [h] using g
  · have g := index_lt_index w i _ j (low w z) h jb
    rw [index_high_low] at g
    exact g.le

theorem max_cluster_pick (w : ℕ) (s : Tree) (ts : List (ℕ × Tree))
    (sv : Valid (highWidth w) s) (cv : ∀ i, Valid (lowWidth w) (cluster ts i))
    (hm : ∀ i, Key (highWidth w) s i ↔ (minimum (cluster ts i)).isSome)
    (r : ℕ) :
    let b := ((maximum s).bind fun i => (maximum (cluster ts i)).map (index w i)).getD r
    (b = r ∨ clustered w ts b) ∧ r ≤ max r b ∧ (∀ z, clustered w ts z → z ≤ b) ∧
      ((∀ z, clustered w ts z → r ≤ z) → r ≤ b) := by
  cases hs : maximum s with
  | none =>
    have ns : s = .empty := by cases s <;> simp [maximum] at hs ⊢
    have no (z : ℕ) : ¬clustered w ts z := fun h =>
      key_empty _ _ (ns ▸ (hm _).mpr (present_min _ _ _ h))
    simp [hs, no]
  | some i =>
    obtain ⟨ik,imax⟩ := (maximum_spec _ _ sv i).mp hs
    obtain ⟨j,hj⟩ := summary_child_max w s ts hm i ik
    obtain ⟨jk,jmax⟩ := (maximum_spec _ _ (cv i) j).mp hj
    have jb := bounded _ _ (cv i) _ jk
    have existsY := (clustered_index w i j ts jb).mpr jk
    simp only [hs,Option.some_bind,hj,Option.map_some,Option.getD_some]
    refine ⟨.inr existsY,le_max_left _ _,?_,fun hr => hr _ existsY⟩
    intro z hz
    have sh := (hm _).mpr (present_min _ _ _ hz)
    rcases Nat.eq_or_lt_of_le (imax _ sh) with h | h
    · have hl := jmax (low w z) (h ▸ hz)
      have g := (index_compare_le w i (low w z) j).mpr hl
      rw [← h,index_high_low,h] at g
      exact g
    · have g := index_lt_index w _ i (low w z) j h (low_lt_base w z)
      rw [index_high_low] at g
      exact g.le

theorem cluster_erase_update (w y : ℕ) (ts : List (ℕ × Tree)) (c' : Tree)
    (h : ∀ l, Key (lowWidth w) c' l ↔
      Key (lowWidth w) (cluster ts (high w y)) l ∧ l ≠ low w y) :
    ∀ z, clustered w (setCluster ts (high w y) c') z ↔ clustered w ts z ∧ z ≠ y := by
  intro z
  unfold clustered
  rw [cluster_set]
  by_cases e : high w y = high w z
  · rw [if_pos e,h,e]
    have eq : z = y ↔ low w z = low w y :=
      ⟨fun q => q ▸ rfl, fun q => (pair_index_eq w y z).mp ⟨e.symm,q⟩⟩
    rw [Ne,Ne,eq]
  · have neq : z ≠ y := fun q => e (q ▸ rfl)
    simp [e,neq]


theorem valid_after_cluster_erase (w a b x y a' : ℕ) (s s' c' : Tree)
    (ts : List (ℕ × Tree)) (hw : 1 < w) (old : Valid w (.node a b s ts))
    (hay : clustered w ts y) (ab : a < b)
    (promote : (x = a ∧ a' = y ∧ ∀ z, clustered w ts z → y ≤ z) ∨
      (x ≠ a ∧ a' = a ∧ y = x))
    (cv : Valid (lowWidth w) c')
    (ck : ∀ l, Key (lowWidth w) c' l ↔
      Key (lowWidth w) (cluster ts (high w y)) l ∧ l ≠ low w y)
    (sv : Valid (highWidth w) s')
    (summ : ∀ i, Key (highWidth w) s' i ↔ (minimum (cluster (setCluster ts (high w y) c') i)).isSome) :
    let cs := setCluster ts (high w y) c'
    let b' := if y = b then ((maximum s').bind fun k => (maximum (cluster cs k)).map (index w k)).getD a' else b
    let out := Tree.node a' b' s' cs
    Valid w out ∧ ∀ z, Key w out z ↔ Key w (.node a b s ts) z ∧ z ≠ x := by
  dsimp only
  let cs := setCluster ts (high w y) c'
  let b' := if y = b then ((maximum s').bind fun k => (maximum (cluster cs k)).map (index w k)).getD a' else b
  let out := Tree.node a' b' s' cs
  change Valid w out ∧ ∀ z, Key w out z ↔ _
  have ext := local_extrema w a b s ts old
  have inv := valid_clusters w a b s ts hw old
  have cex := cluster_erase_update w y ts c' ck
  have allChild (k : ℕ) : Valid (lowWidth w) (cluster cs k) := by
    dsimp [cs]
    rw [cluster_set]
    split
    · exact cv
    · exact (valid_children w a b s ts hw old).2 k
  have ay := clustered_lt w a b s ts hw old y hay
  have kx (z : ℕ) : Key w out z ↔ Key w (.node a b s ts) z ∧ z ≠ x := by
    change Key w (.node a' b' s' cs) z ↔ _
    rw [clustered_node w a' b' s' cs hw,clustered_node w a b s ts hw,cex]
    rcases promote with ⟨eqX,eqA,_⟩ | ⟨xa,eqA,eqY⟩
    · subst x
      subst a'
      constructor
      · rintro (eq | ⟨hz,_⟩)
        · subst z
          exact ⟨.inr hay,ne_of_gt ay⟩
        · exact ⟨.inr hz,ne_of_gt (clustered_lt w a b s ts hw old z hz)⟩
      · rintro ⟨az | hz,ne⟩
        · contradiction
        · by_cases eq : z = y
          · exact .inl eq
          · exact .inr ⟨hz,eq⟩
    · subst a'
      subst y
      constructor
      · rintro (eq | ⟨hz,ne⟩)
        · subst z
          exact ⟨.inl rfl,Ne.symm xa⟩
        · exact ⟨.inr hz,ne⟩
      · rintro ⟨az | hz,ne⟩
        · exact .inl az
        · exact .inr ⟨hz,ne⟩
  have amin (z : ℕ) (hz : clustered w cs z) : a' < z := by
    obtain ⟨oldZ,ne⟩ := (cex z).mp hz
    rcases promote with ⟨_,eqA,h⟩ | ⟨_,eqA,_⟩
    · rw [eqA]
      exact lt_of_le_of_ne (h z oldZ) (Ne.symm ne)
    · rw [eqA]
      exact clustered_lt w a b s ts hw old z oldZ
  have bmax : Key w out b' ∧ ∀ z, Key w out z → z ≤ b' := by
    by_cases ey : y = b
    · have eq : b' = ((maximum s').bind fun k => (maximum (cluster cs k)).map (index w k)).getD a' := if_pos ey
      obtain ⟨bk,_,bound,sm⟩ := max_cluster_pick w s' cs sv allChild summ a'
      rw [← eq] at bk bound sm
      refine ⟨(clustered_node w a' b' s' cs hw b').mpr bk,?_⟩
      intro z hz
      rcases (clustered_node w a' b' s' cs hw z).mp hz with rfl | hz
      · exact sm (fun y hy => (amin y hy).le)
      · exact bound z hz
    · have eq : b' = b := if_neg ey
      have bx : b ≠ x := by
        rcases promote with ⟨rfl,_,_⟩ | ⟨_,_,rfl⟩
        · exact ne_of_gt ab
        · exact Ne.symm ey
      rw [eq]
      exact ⟨(kx b).mpr ⟨ext.2.2.1,bx⟩,fun z hz => (ext.2.2.2 z ((kx z).mp hz).1).2⟩
  refine ⟨?_,kx⟩
  change Valid w (.node a' b' s' cs)
  rw [Valid,dif_pos hw]
  refine ⟨⟨?_,bounded w _ old _ ((kx _).mp bmax.1).1,bmax.1,?_,?_⟩,sv,allChild⟩
  · exact bmax.2 a' ((key_node ..).mpr (.inl rfl))
  · intro z hz
    refine ⟨?_,bmax.2 z hz⟩
    rcases (clustered_node w a' b' s' cs hw z).mp hz with rfl | hz
    · exact le_rfl
    · exact (amin _ hz).le
  · intro _
    refine ⟨?_,summ⟩
    intro i l kl
    have lb := bounded _ _ (allChild i) _ kl
    have hh := (clustered_index w i l cs lb).mpr kl
    have kk := (cex _).mp hh
    have oo := (clustered_index w i l ts lb).mp kk.1
    exact ⟨(inv.1 _ _ oo).1,lb,amin _ hh⟩


theorem equal_extrema_key (w : ℕ) (t : Tree) (v : Valid w t)
    (e : minimum t = maximum t) (hx : Key w t x) (hz : Key w t z) : z = x := by
  cases t with
  | empty => exact (key_empty w x hx).elim
  | node a b s ts =>
    have e' : a = b := Option.some.inj e
    have ex := local_extrema w a b s ts v
    have a1 := ex.2.2.2 x hx
    have a2 := ex.2.2.2 z hz
    omega

theorem distinct_extrema_remaining (w : ℕ) (t : Tree) (v : Valid w t)
    (e : minimum t ≠ maximum t) (x : ℕ) : ∃ z, Key w t z ∧ z ≠ x := by
  cases t with
  | empty => exact (e rfl).elim
  | node a b s ts =>
    by_cases h : a = x
    · refine ⟨b,(local_extrema w a b s ts v).2.2.1,?_⟩
      intro q
      exact e (by simp [minimum,maximum,h,q])
    · exact ⟨a,(key_node ..).mpr (.inl rfl),h⟩

theorem erase_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t)
    (hx : Key w t x) :
    Valid w (erase w t x) ∧ ∀ z, Key w (erase w t x) z ↔ Key w t z ∧ z ≠ x := by
  cases t with
  | empty => exact (key_empty w x hx).elim
  | node a b s ts =>
    rw [erase]
    have ext := local_extrema w a b s ts v
    by_cases e : a = b
    · rw [if_pos e]
      refine ⟨valid_empty w,?_⟩
      intro z
      simp only [key_empty,false_iff]
      exact fun ⟨hz,ne⟩ => ne (equal_extrema_key _ _ v (by simp [minimum,maximum,e]) hx hz)
    · rw [if_neg e]
      have ab := lt_of_le_of_ne ext.1 e
      by_cases hw : 1 < w
      · rw [dif_pos hw]
        have inv := valid_clusters w a b s ts hw v
        have vc := valid_children w a b s ts hw v
        obtain ⟨y,ey,ky,policy⟩ :
            ∃ y, (if x = a then (minimum s).bind fun i => (minimum (cluster ts i)).map (index w i)
                else some x) = some y ∧ clustered w ts y ∧
              ((x = a ∧ (if x = a then y else a) = y ∧ ∀ z, clustered w ts z → y ≤ z) ∨
              (x ≠ a ∧ (if x = a then y else a) = a ∧ y = x)) := by
          by_cases xa : x = a
          · have kb := ((clustered_node w a b s ts hw b).mp ext.2.2.1).resolve_left (ne_of_gt ab)
            obtain ⟨y,hy,ky,kLeast⟩ := min_cluster_pick w s ts vc.1 vc.2 inv.2 ⟨b,kb⟩
            exact ⟨y,by simp [xa,hy],ky,.inl ⟨xa,by simp [xa],kLeast⟩⟩
          · exact ⟨x,by simp [xa],((clustered_node w a b s ts hw x).mp hx).resolve_left xa,
                       .inr ⟨xa,by simp [xa],rfl⟩⟩
        simp only [ey]
        let i := high w y
        let j := low w y
        let c := cluster ts i
        have hc : Key (lowWidth w) c j := ky
        have hi : Key (highWidth w) s i := (inv.2 i).mpr (present_min _ _ j hc)
        by_cases ec : minimum c = maximum c
        · have ec' : minimum (cluster ts (high w y)) = maximum (cluster ts (high w y)) := ec
          simp only [if_pos ec']
          obtain ⟨sv,sk⟩ := erase_correct (highWidth w) s i vc.1 hi
          have ck (l : ℕ) : Key (lowWidth w) .empty l ↔ Key (lowWidth w) c l ∧ l ≠ j := by
            simp only [key_empty,false_iff]
            exact fun ⟨h,ne⟩ => ne (equal_extrema_key _ _ (vc.2 i) ec hc h)
          have summ (k : ℕ) : Key (highWidth w) (erase (highWidth w) s i) k ↔
              (minimum (cluster (setCluster ts i .empty) k)).isSome := by
            rw [sk,cluster_set]
            by_cases h : i = k
            · subst k
              simp [minimum]
            · simp [h, Ne.symm h, inv.2]
          exact valid_after_cluster_erase w a b x y (if x = a then y else a) s _ .empty ts hw v ky ab
            policy (valid_empty _) ck sv summ
        · have ec' : minimum (cluster ts (high w y)) ≠ maximum (cluster ts (high w y)) := ec
          simp only [if_neg ec']
          obtain ⟨cv,ck⟩ := erase_correct (lowWidth w) c j (vc.2 i) hc
          obtain ⟨r,oldR,neR⟩ := distinct_extrema_remaining _ c (vc.2 i) ec j
          have newR := (ck r).mpr ⟨oldR,neR⟩
          have summ (k : ℕ) : Key (highWidth w) s k ↔
              (minimum (cluster (setCluster ts i (erase (lowWidth w) c j)) k)).isSome := by
            rw [cluster_set]
            by_cases h : i = k
            · subst k
              exact ⟨fun _ => by simpa only [if_true] using present_min _ _ _ newR,fun _ => hi⟩
            · simpa only [if_neg h] using inv.2 k
          exact valid_after_cluster_erase w a b x y (if x = a then y else a) s s _ ts hw v ky ab
            policy cv ck vc.1 summ
      · rw [dif_neg hw]
        have hOpt := (key_node w a b s ts x).mp hx
        rw [if_neg hw] at hOpt
        have d : (if x = a then b else a) < 2^w := by split <;> omega
        refine ⟨valid_singleton _ _ d,?_⟩
        intro z
        rw [key_singleton,key_node,if_neg hw]
        by_cases eq : x = a
        · subst x
          rw [if_pos rfl]
          omega
        · rw [if_neg eq]
          omega
termination_by w
decreasing_by all_goals first | exact lowWidth_lt hw | exact highWidth_lt hw

theorem insertSet_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t) (h : x < 2^w) :
    Valid w (insertSet w t x) ∧ ∀ z, Key w (insertSet w t x) z ↔ z = x ∨ Key w t z := by
  unfold insertSet
  by_cases hx : Key w t x
  · have m := (member_correct w t x v).mpr hx
    simp only [m, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
    exact ⟨v,fun z => ⟨Or.inr, fun h => h.elim (fun h => h ▸ hx) id⟩⟩
  · have m : member w t x = false := Bool.eq_false_iff.mpr (fun hm => hx ((member_correct w t x v).mp hm))
    simpa [h,m] using insert_correct w t x v h hx

theorem eraseSet_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t) :
    Valid w (eraseSet w t x) ∧ ∀ z, Key w (eraseSet w t x) z ↔ Key w t z ∧ z ≠ x := by
  unfold eraseSet
  by_cases hx : Key w t x
  · have m := (member_correct w t x v).mpr hx
    simpa [m] using erase_correct w t x v hx
  · have m : member w t x = false := Bool.eq_false_iff.mpr (fun hm => hx ((member_correct w t x v).mp hm))
    simp only [m,Bool.false_eq_true,if_false]
    exact ⟨v, fun z => ⟨fun hz => ⟨hz,fun eq => hx (eq ▸ hz)⟩,And.left⟩⟩

end CLRS.VEB.VanEmdeBoas
