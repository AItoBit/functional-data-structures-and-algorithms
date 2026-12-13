import ComputationalGeometry.ClosestSeven

namespace CLRS.ComputationalGeometry.Closest

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

set_option maxHeartbeats 0 in
/-- At least two of the three undirected Hamilton cycles on four labels
have total variation at most twice the width of an interval on a line. -/
theorem interval_cycles (l r a b c d : K)
    (al : l≤a) (ar : a≤r) (bl : l≤b) (br : b≤r)
    (cl : l≤c) (cr : c≤r) (dl : l≤d) (dr : d≤r) :
    let A := |a-b|+|b-c|+|c-d|+|a-d| ≤ 2*(r-l)
    let B := |a-b|+|b-d|+|c-d|+|a-c| ≤ 2*(r-l)
    let C := |a-c|+|b-c|+|b-d|+|a-d| ≤ 2*(r-l)
    (A∧B) ∨ (A∧C) ∨ (B∧C) := by
  dsimp only
  by_cases ab : a≤b <;> by_cases ac : a≤c <;> by_cases ad : a≤d <;>
    by_cases bc : b≤c <;> by_cases bd : b≤d <;> by_cases cd : c≤d
  all_goals
    first
    | exfalso; linarith
    | skip
  all_goals
    first
    | simp only [abs_of_nonpos (sub_nonpos.mpr ab)]
    | simp only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ab))]
    first
    | simp only [abs_of_nonpos (sub_nonpos.mpr ac)]
    | simp only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ac))]
    first
    | simp only [abs_of_nonpos (sub_nonpos.mpr ad)]
    | simp only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ad))]
    first
    | simp only [abs_of_nonpos (sub_nonpos.mpr bc)]
    | simp only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge bc))]
    first
    | simp only [abs_of_nonpos (sub_nonpos.mpr bd)]
    | simp only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge bd))]
    first
    | simp only [abs_of_nonpos (sub_nonpos.mpr cd)]
    | simp only [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge cd))]
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem manhattan_lower {a b : Point K} {δ : K} (hd : 0 ≤ δ)
    (h : δ^2 ≤ distanceSq a b) : δ ≤ |a.1-b.1|+|a.2-b.2| := by
  apply (sq_le_sq₀ hd (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  have pos := mul_nonneg (abs_nonneg (a.1-b.1)) (abs_nonneg (a.2-b.2))
  have a2 : |a.1-b.1|^2=(a.1-b.1)^2 := sq_abs _
  have b2 : |a.2-b.2|^2=(a.2-b.2)^2 := sq_abs _
  unfold distanceSq at h
  nlinarith only [pos,a2,b2,h]

def InRectangle (x y w h : K) (p : Point K) : Prop :=
  x ≤ p.1 ∧ p.1 ≤ x+w ∧ y ≤ p.2 ∧ p.2 ≤ y+h

theorem four_in_rectangle {x y δ h : K} (hd : 0 ≤ δ) (hh : h < δ)
    {a b c d : Point K}
    (ar : InRectangle x y δ h a) (br : InRectangle x y δ h b)
    (cr : InRectangle x y δ h c) (dr : InRectangle x y δ h d)
    (ab : δ^2 ≤ distanceSq a b) (ac : δ^2 ≤ distanceSq a c) (ad : δ^2 ≤ distanceSq a d)
    (bc : δ^2 ≤ distanceSq b c) (bd : δ^2 ≤ distanceSq b d) (cd : δ^2 ≤ distanceSq c d) : False := by
  have A := interval_cycles x (x+δ) a.1 b.1 c.1 d.1
    ar.1 ar.2.1 br.1 br.2.1 cr.1 cr.2.1 dr.1 dr.2.1
  have B := interval_cycles y (y+h) a.2 b.2 c.2 d.2
    ar.2.2.1 ar.2.2.2 br.2.2.1 br.2.2.2 cr.2.2.1 cr.2.2.2 dr.2.2.1 dr.2.2.2
  have ab := manhattan_lower hd ab
  have ac := manhattan_lower hd ac
  have ad := manhattan_lower hd ad
  have bc := manhattan_lower hd bc
  have bd := manhattan_lower hd bd
  have cd := manhattan_lower hd cd
  rcases A with ⟨a1,a2⟩|⟨a1,a3⟩|⟨a2,a3⟩ <;>
    rcases B with ⟨b1,b2⟩|⟨b1,b3⟩|⟨b2,b3⟩ <;> linarith

theorem at_most_three {x y δ h : K} (hd : 0 ≤ δ) (hh : h < δ) (xs : List (Point K))
    (inside : ∀ a ∈ xs, InRectangle x y δ h a)
    (sep : xs.Pairwise (fun a b => δ^2 ≤ distanceSq a b)) : xs.length ≤ 3 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      cases xs with
      | nil => simp
      | cons c xs =>
        cases xs with
        | nil => simp
        | cons d xs =>
          have A := List.pairwise_cons.mp sep
          have B := List.pairwise_cons.mp A.2
          have C := List.pairwise_cons.mp B.2
          exact (four_in_rectangle hd hh (inside a (by simp)) (inside b (by simp))
            (inside c (by simp)) (inside d (by simp))
            (A.1 b (by simp)) (A.1 c (by simp)) (A.1 d (by simp))
            (B.1 c (by simp)) (B.1 d (by simp)) (C.1 d (by simp))).elim

theorem six_in_split_rectangle {cut low δ h : K} (hd : 0 ≤ δ) (hh : h < δ)
    (xs : List (TaggedPoint K))
    (inside : ∀ a ∈ xs, InRectangle (leftEdge cut δ a.1) low δ h a.2)
    (sep : xs.Pairwise (fun a b => a.1=b.1 → δ^2 ≤ distanceSq a.2 b.2)) :
    xs.length ≤ 6 := by
  have side (s : Bool) : (xs.filter (fun a => a.1 == s)).length ≤ 3 := by
    let filtered := xs.filter (fun a => a.1 == s)
    have each (a : TaggedPoint K) (m : a ∈ filtered) : a.1=s := by
      exact beq_iff_eq.mp (List.mem_filter.mp m).2
    have boxes (a : Point K) (ma : a ∈ filtered.map Prod.snd) :
        InRectangle (leftEdge cut δ s) low δ h a := by
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
      rw [← each p mp]
      exact inside p (List.mem_of_mem_filter mp)
    have pack : (filtered.map Prod.snd).Pairwise (fun a b => δ^2 ≤ distanceSq a b) := by
      rw [List.pairwise_map,List.pairwise_iff_forall_sublist]
      intro a b sub
      have ha : a ∈ filtered := sub.subset (by simp)
      have hb : b ∈ filtered := sub.subset (by simp)
      exact (List.pairwise_iff_forall_sublist.mp (sep.filter _) sub) ((each a ha).trans (each b hb).symm)
    have bound := at_most_three hd hh (filtered.map Prod.snd) boxes pack
    simpa using bound
  have split := List.length_eq_length_filter_add (l:=xs) (fun a => a.1 == true)
  have changeFilter : (fun a : TaggedPoint K => !(a.1 == true)) = (fun a => a.1 == false) := by
    funext a
    cases a.1 <;> rfl
  rw [changeFilter] at split
  have l := side false
  have r := side true
  omega

/-- Exercise 33.4-2. Use the actual vertical separation of an improving
pair, which is strictly smaller than the incumbent distance. -/
theorem five_between_improving {cut δ : K} (hd : 0 < δ)
    (a b : TaggedPoint K) (middle : List (TaggedPoint K))
    (ys : (a :: (middle++[b])).Pairwise (fun p q => p.2.2≤q.2.2))
    (strip : ∀ p ∈ a :: (middle++[b]), InStrip cut δ p)
    (sep : (a :: (middle++[b])).Pairwise (fun p q => p.1=q.1 → δ^2 ≤ distanceSq p.2 q.2))
    (close : distanceSq a.2 b.2 < δ^2) :
    middle.length+1 ≤ 5 := by
  have ab : a.2.2 ≤ b.2.2 := (List.pairwise_cons.mp ys).1 b (by simp)
  have h : b.2.2-a.2.2 < δ := by
    have yy : (b.2.2-a.2.2)^2 < δ^2 := by
      unfold distanceSq at close
      have x := sq_nonneg (a.2.1-b.2.1)
      nlinarith only [close,x]
    exact (sq_lt_sq₀ (sub_nonneg.mpr ab) hd.le).mp yy
  have each (p : TaggedPoint K) (hp : p ∈ a :: (middle++[b])) :
      InRectangle (leftEdge cut δ p.1) a.2.2 δ (b.2.2-a.2.2) p.2 := by
    obtain ⟨xl,xr⟩ := strip p hp
    have tail := (List.pairwise_cons.mp ys).2
    have yl : a.2.2≤p.2.2 := by
      rcases List.mem_cons.mp hp with rfl|mem
      · exact le_rfl
      · exact (List.pairwise_cons.mp ys).1 p mem
    have yr : p.2.2≤b.2.2 := by
      rcases List.mem_cons.mp hp with rfl|mem
      · exact ab
      · rcases List.mem_append.mp mem with mid|last
        · exact tail.rel_of_mem_append mid (by simp)
        · simpa [List.mem_singleton.mp last]
    exact ⟨xl,xr,yl,by linarith⟩
  have bound := six_in_split_rectangle hd.le h _ each sep
  simp at bound
  omega

end CLRS.ComputationalGeometry.Closest
