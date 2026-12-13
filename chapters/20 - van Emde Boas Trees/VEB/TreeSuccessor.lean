import VEB.TreeInsert

namespace CLRS.VEB.VanEmdeBoas

theorem index_lt_index (w i j l r : ℕ) (h : i < j) (hl : l < base w) :
    index w i l < index w j r := by
  have b := Nat.mul_le_mul_right (base w) (show i+1 ≤ j by omega)
  rw [Nat.add_mul, Nat.one_mul] at b
  unfold index
  omega

theorem index_compare (w i l r : ℕ) :
    index w i l < index w i r ↔ l < r := by simp [index]

theorem index_compare_le (w i l r : ℕ) :
    index w i l ≤ index w i r ↔ l ≤ r := by simp [index]

theorem high_strict_if (w x z : ℕ) (h : x < z)
    (other : low w z ≤ low w x) : high w x < high w z := by
  by_contra! h'
  rcases Nat.eq_or_lt_of_le h' with e | e
  · have g := (index_compare_le w (high w x) _ _).mpr other
    rw [← e,index_high_low,e,index_high_low] at g
    omega
  · have g := index_lt_index w _ _ _ (low w x) e (low_lt_base w z)
    rw [index_high_low,index_high_low] at g
    omega

theorem key_of_option (w : ℕ) (t : Tree) (i : ℕ) (k : Key w t i) :
    ∃ z, minimum t = some z := by
  have h := present_min w t i k
  cases e : minimum t with
  | none => simp [e] at h
  | some z => exact ⟨z,rfl⟩

def Success (w : ℕ) (t : Tree) (x : ℕ) : Option ℕ → Prop
  | none => ∀ z, Key w t z → z ≤ x
  | some r => Key w t r ∧ x < r ∧ ∀ z, Key w t z → x < z → r ≤ z

theorem succ_first (w a b : ℕ) (s : Tree) (ts : List (ℕ × Tree)) (x : ℕ)
    (v : Valid w (.node a b s ts)) (h : x < a) :
    Success w (.node a b s ts) x (some a) :=
  ⟨(key_node ..).mpr (.inl rfl),h,fun z hz _ => (local_extrema w a b s ts v).2.2.2 z hz |>.1⟩

theorem succ_local {w a b : ℕ} {s : Tree} {ts : List (ℕ × Tree)} {x : ℕ}
    (v : Valid w (.node a b s ts)) (width : 1 < w) (past : a ≤ x)
    (res : Option ℕ)
    (rec : Success (lowWidth w) (cluster ts (high w x)) (low w x) res)
    (found : ∃ z, Key (lowWidth w) (cluster ts (high w x)) z ∧ low w x < z) :
    Success w (.node a b s ts) x (res.map (index w (high w x))) := by
  cases res with
  | none =>
    obtain ⟨z,hz,g⟩ := found
    have q := rec z hz
    omega
  | some l =>
    obtain ⟨hm,hgt,hmn⟩ := rec
    have bound := bounded _ _ ((valid_children w a b s ts width v).2 _) _ hm
    simp only [Option.map_some,Success]
    refine ⟨key_of_cluster w a b s ts width _ _ bound hm,?_,?_⟩
    · have h := (index_compare w (high w x) (low w x) l).mpr hgt
      rwa [index_high_low] at h
    · intro z hz higher
      rw [key_node,if_pos width] at hz
      rcases hz with rfl | hz
      · omega
      · rcases lt_trichotomy (high w z) (high w x) with less | eq | greater
        · have g := index_lt_index w _ _ _ (low w x) less (low_lt_base w z)
          rw [index_high_low,index_high_low] at g
          omega
        · have g : low w x < low w z := by
            refine (index_compare w (high w x) _ _).mp ?_
            rwa [← eq,index_high_low,eq,index_high_low]
          rw [eq] at hz
          have m := (index_compare_le w (high w x) l (low w z)).mpr (hmn _ hz g)
          rw [← eq,index_high_low,eq] at m
          exact m
        · have g := index_lt_index w _ _ l (low w z) greater bound
          rw [index_high_low] at g
          exact g.le

theorem succ_other {w a b : ℕ} {s : Tree} {ts : List (ℕ × Tree)} {x : ℕ}
    (v : Valid w (.node a b s ts)) (width : 1 < w) (past : a ≤ x)
    (res : Option ℕ) (rec : Success (highWidth w) s (high w x) res)
    (noneLocal : ∀ l, Key (lowWidth w) (cluster ts (high w x)) l → l ≤ low w x) :
    Success w (.node a b s ts) x (res.bind fun j => (minimum (cluster ts j)).map (index w j)) := by
  have both := valid_clusters w a b s ts width v
  have vc := (valid_children w a b s ts width v).2
  have whereZ (z : ℕ) (hz : Key w (.node a b s ts) z) (higher : x < z) :
      Key (lowWidth w) (cluster ts (high w z)) (low w z) ∧ high w x < high w z := by
    have gt : z ≠ a := by omega
    rw [key_node,if_pos width,or_iff_right gt] at hz
    refine ⟨hz,?_⟩
    have le : high w x ≤ high w z := Nat.div_le_div_right (Nat.le_of_lt higher)
    by_contra! ge
    have eq := Nat.le_antisymm le ge
    have q : low w z ≤ low w x := noneLocal _ (eq.symm ▸ hz)
    exact (Nat.not_lt_of_ge ge) (high_strict_if w x z higher q)
  cases res with
  | none =>
    simp only [Option.bind_none,Success]
    intro z hz
    by_cases h : z ≤ x
    · exact h
    · obtain ⟨hz',gt⟩ := whereZ z hz (Nat.lt_of_not_ge h)
      have sh := (both.2 _).mpr (present_min _ _ _ hz')
      exact ((Nat.not_lt_of_ge (rec _ sh)) gt).elim
  | some i =>
    obtain ⟨ih,keyHigher,least⟩ := rec
    have ne := (both.2 i).mp ih
    obtain ⟨j,hj⟩ : ∃ j, minimum (cluster ts i) = some j := by
      cases h : minimum (cluster ts i) with
      | none => simp [h] at ne
      | some v => exact ⟨v,rfl⟩
    obtain ⟨pk,pmin⟩ := (minimum_spec _ _ (vc i) j).mp hj
    have jb := bounded _ _ (vc i) j pk
    simp only [Option.some_bind,hj,Option.map_some,Success]
    refine ⟨key_of_cluster w a b s ts width i j jb pk,?_,?_⟩
    · have g := index_lt_index w _ _ _ j keyHigher (low_lt_base w x)
      rwa [index_high_low] at g
    · intro z hz higher
      obtain ⟨hz',gt⟩ := whereZ z hz higher
      have sh := (both.2 _).mpr (present_min _ _ _ hz')
      have h := least _ sh gt
      rcases Nat.eq_or_lt_of_le h with eq | less
      · have pm := pmin (low w z) (eq ▸ hz')
        have g := (index_compare_le w i j (low w z)).mpr pm
        rw [eq]
        simpa only [eq,index_high_low] using g
      · have g := index_lt_index w _ _ j (low w z) less jb
        rw [index_high_low] at g
        exact g.le

theorem successor_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t) :
    Success w t x (successor w t x) := by
  cases t with
  | empty => simp [successor,Success,key_empty]
  | node a b s ts =>
    rw [successor]
    by_cases hw : 1 < w
    · rw [dif_pos hw]
      by_cases h : x < a
      · rw [if_pos h]
        exact succ_first w a b s ts x v h
      · rw [if_neg h]
        have past := Nat.le_of_not_gt h
        have vc := valid_children w a b s ts hw v
        cases hc : cluster ts (high w x) with
        | empty =>
          simpa only [hc] using succ_other v hw past _ (successor_correct _ s _ vc.1)
            (fun l z => (key_empty _ l (hc ▸ z)).elim)
        | node ca cb sm cts =>
          by_cases gt : low w x < cb
          · have maxHere : Key (lowWidth w) (cluster ts (high w x)) cb :=
              hc.symm ▸ (local_extrema _ ca cb sm cts (hc ▸ vc.2 _)).2.2.1
            have rec := successor_correct (lowWidth w) (cluster ts (high w x)) (low w x) (vc.2 _)
            simpa only [hc,if_pos gt] using succ_local v hw past _ rec ⟨cb,maxHere,gt⟩
          · have noneLocal (l : ℕ) (kl : Key (lowWidth w) (cluster ts (high w x)) l) :
                l ≤ low w x :=
              ((local_extrema _ ca cb sm cts (hc ▸ vc.2 _)).2.2.2 l (hc ▸ kl)).2.trans (Nat.le_of_not_gt gt)
            simpa only [hc,if_neg gt] using succ_other v hw past _ (successor_correct _ s _ vc.1) noneLocal
    · rw [dif_neg hw]
      by_cases h : x < a
      · rw [if_pos h]
        exact succ_first w a b s ts x v h
      · rw [if_neg h]
        by_cases g : x < b
        · rw [if_pos g]
          refine ⟨(local_extrema w a b s ts v).2.2.1,g,?_⟩
          intro z hz gt
          rw [key_node,if_neg hw] at hz
          rcases hz with rfl | rfl
          · omega
          · exact Nat.le_refl _
        · rw [if_neg g]
          intro z hz
          exact ((local_extrema w a b s ts v).2.2.2 z hz).2.trans (Nat.le_of_not_gt g)
termination_by w
decreasing_by all_goals first | exact lowWidth_lt hw | exact highWidth_lt hw

end CLRS.VEB.VanEmdeBoas
