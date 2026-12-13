import VEB.TreeSuccessor

namespace CLRS.VEB.VanEmdeBoas

def Predecessor (w : ℕ) (t : Tree) (x : ℕ) : Option ℕ → Prop
  | none => ∀ z, Key w t z → x ≤ z
  | some r => Key w t r ∧ r < x ∧ ∀ z, Key w t z → z < x → z ≤ r

theorem pred_last (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree)) (x : ℕ)
    (v : Valid w (.node a b s ts)) (h : b < x) :
    Predecessor w (.node a b s ts) x (some b) :=
  ⟨(local_extrema w a b s ts v).2.2.1,h,
    fun z hz _ => (local_extrema w a b s ts v).2.2.2 z hz |>.2⟩

theorem pred_local {w a b : ℕ} {s : Tree} {ts : List (ℕ × Tree)} {x : ℕ}
    (v : Valid w (.node a b s ts)) (width : 1 < w)
    (res : Option ℕ)
    (rec : Predecessor (lowWidth w) (cluster ts (high w x)) (low w x) res)
    (found : ∃ z, Key (lowWidth w) (cluster ts (high w x)) z ∧ z < low w x) :
    Predecessor w (.node a b s ts) x (res.map (index w (high w x))) := by
  cases res with
  | none =>
    obtain ⟨z,hz,g⟩ := found
    have q := rec z hz
    omega
  | some l =>
    obtain ⟨hm,hgt,hmn⟩ := rec
    have hj := (valid_clusters w a b s ts width v).1 _ _ hm
    simp only [Option.map_some,Predecessor]
    refine ⟨key_of_cluster w a b s ts width _ _ hj.2.1 hm,?_,?_⟩
    · have h := (index_compare w (high w x) l (low w x)).mpr hgt
      rwa [index_high_low] at h
    · intro z hz smaller
      rw [key_node,if_pos width] at hz
      rcases hz with rfl | hz
      · exact hj.2.2.le
      · rcases lt_trichotomy (high w z) (high w x) with less | eq | greater
        · have g := index_lt_index w _ _ _ l less (low_lt_base w z)
          rw [index_high_low] at g
          exact g.le
        · have g : low w z < low w x := by
            refine (index_compare w (high w x) _ _).mp ?_
            rwa [← eq,index_high_low,eq,index_high_low]
          rw [eq] at hz
          have m := (index_compare_le w (high w x) (low w z) l).mpr (hmn _ hz g)
          rw [← eq,index_high_low,eq] at m
          exact m
        · have g := index_lt_index w _ _ _ (low w z) greater (low_lt_base w x)
          rw [index_high_low,index_high_low] at g
          omega

theorem pred_other {w a b : ℕ} {s : Tree} {ts : List (ℕ × Tree)} {x : ℕ}
    (v : Valid w (.node a b s ts)) (width : 1 < w)
    (res : Option ℕ) (rec : Predecessor (highWidth w) s (high w x) res)
    (noneLocal : ∀ l, Key (lowWidth w) (cluster ts (high w x)) l → low w x ≤ l) :
    Predecessor w (.node a b s ts) x
      ((res.bind fun j => (maximum (cluster ts j)).map (index w j)).or
        (if a < x then some a else none)) := by
  have both := valid_clusters w a b s ts width v
  have vc := (valid_children w a b s ts width v).2
  have whereZ (z : ℕ) (hz : Key w (.node a b s ts) z) (small : z < x) (ne : z ≠ a) :
      Key (lowWidth w) (cluster ts (high w z)) (low w z) ∧ high w z < high w x := by
    rw [key_node,if_pos width,or_iff_right ne] at hz
    refine ⟨hz,?_⟩
    have le : high w z ≤ high w x := Nat.div_le_div_right (Nat.le_of_lt small)
    by_contra! ge
    have eq := Nat.le_antisymm le ge
    have q : low w x ≤ low w z := noneLocal _ (eq ▸ hz)
    exact (Nat.not_lt_of_ge ge) (high_strict_if w z x small q)
  cases res with
  | none =>
    by_cases h : a < x
    · rw [if_pos h]
      refine ⟨(key_node ..).mpr (.inl rfl),h,?_⟩
      intro z hz smaller
      by_cases ze : z = a
      · exact ze.le
      · obtain ⟨hz',gt⟩ := whereZ z hz smaller ze
        have sh := (both.2 _).mpr (present_min _ _ _ hz')
        exact ((Nat.not_lt_of_ge (rec _ sh)) gt).elim
    · rw [if_neg h]
      intro z hz
      exact (Nat.le_of_not_gt h).trans ((local_extrema w a b s ts v).2.2.2 z hz).1
  | some i =>
    obtain ⟨ih,keyLower,greatest⟩ := rec
    have ne := (both.2 i).mp ih
    obtain ⟨j,hj⟩ : ∃ j, maximum (cluster ts i) = some j := by
      cases h : cluster ts i with
      | empty => simp [h,minimum] at ne
      | node => exact ⟨_,rfl⟩
    obtain ⟨pk,pmax⟩ := (maximum_spec _ _ (vc i) j).mp hj
    have jbound := both.1 i j pk
    simp only [Option.some_bind,hj,Option.map_some,Option.some_or,Predecessor]
    refine ⟨key_of_cluster w a b s ts width i j jbound.2.1 pk,?_,?_⟩
    · have g := index_lt_index w _ _ _ (low w x) keyLower jbound.2.1
      rwa [index_high_low] at g
    · intro z hz smaller
      by_cases ze : z = a
      · exact ze ▸ jbound.2.2.le
      · obtain ⟨hz',gt⟩ := whereZ z hz smaller ze
        have sh := (both.2 _).mpr (present_min _ _ _ hz')
        have h := greatest _ sh gt
        rcases Nat.eq_or_lt_of_le h with eq | less
        · have pm := pmax (low w z) (eq ▸ hz')
          have g := (index_compare_le w i (low w z) j).mpr pm
          rw [← eq,index_high_low,eq] at g
          exact g
        · have g := index_lt_index w _ _ (low w z) j less (low_lt_base w z)
          rw [index_high_low] at g
          exact g.le

theorem predecessor_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t) :
    Predecessor w t x (predecessor w t x) := by
  cases t with
  | empty => simp [predecessor,Predecessor,key_empty]
  | node a b s ts =>
    rw [predecessor]
    by_cases hw : 1 < w
    · rw [dif_pos hw]
      by_cases h : b < x
      · rw [if_pos h]
        exact pred_last w a b s ts x v h
      · rw [if_neg h]
        have vc := valid_children w a b s ts hw v
        cases hc : cluster ts (high w x) with
        | empty =>
          simpa only [hc] using pred_other v hw _ (predecessor_correct _ s _ vc.1)
            (fun l z => (key_empty _ l (hc ▸ z)).elim)
        | node ca cb sm cts =>
          by_cases gt : ca < low w x
          · have minHere : Key (lowWidth w) (cluster ts (high w x)) ca :=
              hc.symm ▸ (key_node ..).mpr (.inl rfl)
            have rec := predecessor_correct (lowWidth w) (cluster ts (high w x)) (low w x) (vc.2 _)
            simpa only [hc,if_pos gt] using pred_local v hw _ rec ⟨ca,minHere,gt⟩
          · have noneLocal (l : ℕ) (kl : Key (lowWidth w) (cluster ts (high w x)) l) :
                low w x ≤ l :=
              (Nat.le_of_not_gt gt).trans ((local_extrema _ ca cb sm cts (hc ▸ vc.2 _)).2.2.2 l (hc ▸ kl)).1
            simpa only [hc,if_neg gt] using pred_other v hw _ (predecessor_correct _ s _ vc.1) noneLocal
    · rw [dif_neg hw]
      by_cases h : b < x
      · rw [if_pos h]
        exact pred_last w a b s ts x v h
      · rw [if_neg h]
        by_cases g : a < x
        · rw [if_pos g]
          refine ⟨(key_node ..).mpr (.inl rfl),g,?_⟩
          intro z hz gt
          rw [key_node,if_neg hw] at hz
          rcases hz with rfl | rfl
          · exact Nat.le_refl _
          · omega
        · rw [if_neg g]
          intro z hz
          exact (Nat.le_of_not_gt g).trans ((local_extrema w a b s ts v).2.2.2 z hz).1
termination_by w
decreasing_by all_goals first | exact lowWidth_lt hw | exact highWidth_lt hw

end CLRS.VEB.VanEmdeBoas
