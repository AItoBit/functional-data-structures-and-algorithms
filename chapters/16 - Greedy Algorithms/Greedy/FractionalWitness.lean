import Greedy.FractionalMedian

namespace CLRS.Greedy.Fractional

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Reconstruct amounts in the original order, sharing remaining capacity among
items of the threshold density. -/
def allocate (p rem : R) : List (Item R) → List R
  | [] => []
  | a::xs =>
    if p < a.density then a.supply :: allocate p rem xs
    else if p = a.density then
      let take := min rem a.supply
      take :: allocate p (rem-take) xs
    else 0 :: allocate p rem xs

theorem min_split {rem a b : R} (hb : 0 ≤ b) :
    min rem a + min (rem - min rem a) b = min rem (a+b) := by
  by_cases h : rem ≤ a
  · rw [min_eq_left h,sub_self,min_eq_left hb,add_zero]
    exact (min_eq_left (h.trans (le_add_of_nonneg_right hb))).symm
  · have e := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right e]
    by_cases q : rem-a ≤ b
    · rw [min_eq_left q,min_eq_left (sub_le_iff_le_add'.mp q)]
      ring
    · have r := le_of_lt (lt_of_not_ge q)
      rw [min_eq_right r,min_eq_right (le_sub_iff_add_le'.mp r)]

theorem allocate_spec (p rem : R) (xs : List (Item R)) (h : 0 ≤ rem) (hg : Good xs) :
    Saturates p xs (allocate p rem xs) ∧
    (allocate p rem xs).sum = upper p xs + min rem (equalMass p xs) := by
  induction xs generalizing rem with
  | nil => simp [allocate,Saturates,upper,greater,equalMass,total,min_eq_right h]
  | cons a xs ih =>
    have ha := (hg a (by simp)).1
    have hs : Good xs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    rcases lt_trichotomy p a.density with lt | eq | gt
    · obtain ⟨cert,mass⟩ := ih rem h hs
      constructor
      · rw [allocate,if_pos lt]
        exact .cons ⟨ha,le_rfl,fun _ => rfl,fun g => (lt.asymm g).elim⟩ cert
      · simp [allocate,lt,lt.ne,upper,greater,equalMass,total] at mass ⊢
        rw [mass]
        ring
    · let take := min rem a.supply
      have ht := sub_nonneg.mpr (min_le_left rem a.supply)
      obtain ⟨cert,mass⟩ := ih (rem-take) ht hs
      constructor
      · rw [allocate,if_neg (by simp [eq]),if_pos eq]
        exact .cons ⟨le_min h ha,min_le_right _ _,fun g => (g.ne eq).elim,
          fun g => (g.ne eq.symm).elim⟩ cert
      · have rest : 0 ≤ equalMass p xs := total_nonneg _ (good_filter _ hs _)
        have mass' := min_split (rem := rem) (a := a.supply) rest
        simp [allocate,← eq,upper,greater,equalMass,total] at mass mass' ⊢
        dsimp [take] at mass
        rw [mass,← mass']
        ring
    · obtain ⟨cert,mass⟩ := ih rem h hs
      constructor
      · rw [allocate,if_neg gt.asymm,if_neg gt.ne']
        exact .cons ⟨le_rfl,ha,fun g => (gt.asymm g).elim,fun _ => rfl⟩ cert
      · simpa [allocate,gt.asymm,gt.ne',upper,greater,equalMass,total] using mass

/-- Linear fractional knapsack, using deterministic groups-of-five selection. -/
def selectFill (cap : R) (xs : List (Item R)) : List R × ℕ :=
  let ans := threshold byFive cap xs
  (allocate ans.1 (cap-upper ans.1 xs) xs, ans.2 + 5*xs.length)

theorem selectFill_optimal (cap : R) (xs : List (Item R)) (hc : 0 ≤ cap) (hg : Good xs) :
    Fits xs (selectFill cap xs).1 ∧ (selectFill cap xs).1.sum ≤ cap ∧
    ∀ other, Fits xs other → other.sum ≤ cap → Value xs other ≤ Value xs (selectFill cap xs).1 := by
  let p := (threshold byFive cap xs).1
  obtain ⟨hp,hu,origin⟩ := threshold_spec byFive cap xs hc hg
  have rem : 0 ≤ cap-upper p xs := sub_nonneg.mpr hu
  obtain ⟨sat,mass⟩ := allocate_spec p (cap-upper p xs) xs rem hg
  have bound : (selectFill cap xs).1.sum ≤ cap := by
    change (allocate p (cap-upper p xs) xs).sum ≤ cap
    rw [mass]
    exact (add_le_add_left (min_le_left _ _) _).trans_eq (add_sub_cancel _ _)
  have compl : p = 0 ∨ (selectFill cap xs).1.sum = cap := by
    rcases origin with ⟨h0,_⟩ | ⟨a,ha,he,hi⟩
    · exact Or.inl h0
    · right
      change (allocate p (cap-upper p xs) xs).sum = cap
      change cap ≤ inclusive p xs at hi
      rw [inclusive_eq] at hi
      rw [mass,min_eq_left (sub_le_iff_le_add'.mpr hi),add_sub_cancel]
  exact ⟨saturates_fits sat,bound,fun _ hf hb => certificate cap p hp sat compl hf hb⟩

omit [IsStrictOrderedRing R] in
theorem selectFill_linear (cap : R) (xs : List (Item R)) :
    (selectFill cap xs).2 ≤ 421*xs.length := by
  have h := threshold_linear (byFive : Median R) cap xs
  change (threshold byFive cap xs).2 ≤ 416*xs.length at h
  change (threshold byFive cap xs).2 + 5*xs.length ≤ _
  omega

end CLRS.Greedy.Fractional
