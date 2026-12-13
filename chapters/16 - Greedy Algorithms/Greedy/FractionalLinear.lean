import Greedy.Fractional
import Mathlib.Tactic.Linarith

namespace CLRS.Greedy.Fractional

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def greater (p : R) (xs : List (Item R)) := xs.filter fun a => decide (p<a.density)
def smaller (p : R) (xs : List (Item R)) := xs.filter fun a => decide (a.density<p)

def total (xs : List (Item R)) : R := (xs.map Item.supply).sum

def upper (p : R) (xs : List (Item R)) := total (greater p xs)

def inclusive (p : R) (xs : List (Item R)) :=
  total (xs.filter fun a => decide (p≤a.density))

def equalMass (p : R) (xs : List (Item R)) :=
  total (xs.filter fun a => decide (p=a.density))

theorem total_nonneg (xs : List (Item R)) (h : Good xs) : 0 ≤ total xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    exact add_nonneg (h a (by simp)).1 (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

omit [IsStrictOrderedRing R] in
theorem good_filter (xs : List (Item R)) (h : Good xs) (p : Item R → Bool) :
    Good (xs.filter p) := fun x hx => h x (List.mem_filter.mp hx).1

theorem upper_le_total (p : R) (xs : List (Item R)) (h : Good xs) :
    upper p xs ≤ total xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have bound := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases q : p<a.density
    · simpa only [upper,greater,total,List.filter_cons,decide_eq_true q,if_true,List.map_cons,List.sum_cons] using
        add_le_add_left bound a.supply
    · simpa only [upper,greater,total,List.filter_cons,decide_eq_false q,if_false,List.map_cons,List.sum_cons] using
        bound.trans (le_add_of_nonneg_left (h a (by simp)).1)

omit [IsStrictOrderedRing R] in
theorem inclusive_eq (p : R) (xs : List (Item R)) :
    inclusive p xs = upper p xs + equalMass p xs := by
  induction xs with
  | nil => simp [inclusive,upper,greater,equalMass,total]
  | cons a xs ih =>
    rcases lt_trichotomy p a.density with l | e | g
    · simp [inclusive,upper,greater,equalMass,total,l,l.le,l.ne] at ih ⊢
      rw [ih]
      ring
    · simp [inclusive,upper,greater,equalMass,total,← e] at ih ⊢
      rw [ih]
      ring
    · simpa [inclusive,upper,greater,equalMass,total, not_le_of_gt g, g.asymm, g.ne'] using ih

omit [IsStrictOrderedRing R] in
theorem split_total (p : R) (xs : List (Item R)) :
    total xs = total (smaller p xs) + inclusive p xs := by
  induction xs with
  | nil => simp [total,smaller,inclusive]
  | cons a xs ih =>
    by_cases q : a.density<p
    · simp [total,smaller,inclusive,q,not_le_of_gt q] at *
      rw [ih]
      ring
    · simp [total,smaller,inclusive,q,le_of_not_gt q] at *
      rw [ih]
      ring

omit [IsStrictOrderedRing R] in
theorem above_high {p t : R} (h : p<t) (xs : List (Item R)) :
    upper t (greater p xs) = upper t xs := by
  unfold upper greater
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases q : t<a.density <;> simp [q, h.trans]

omit [IsStrictOrderedRing R] in
theorem inclusive_high {p t : R} (h : p<t) (xs : List (Item R)) :
    inclusive t (greater p xs) = inclusive t xs := by
  unfold inclusive greater
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases q : t≤a.density <;> simp [q, h.trans_le]

omit [IsStrictOrderedRing R] in
theorem above_low {p t : R} (h : t<p) (xs : List (Item R)) :
    upper t xs = upper t (smaller p xs) + inclusive p xs := by
  induction xs with
  | nil => simp [upper,greater,smaller,inclusive,total]
  | cons a xs ih =>
    by_cases q : a.density<p
    · by_cases s : t<a.density
      · simp [upper,greater,smaller,inclusive,total,q,s,not_le_of_gt q] at *
        rw [ih]
        ring
      · simpa [upper,greater,smaller,inclusive,total,q,s,not_le_of_gt q] using ih
    · have hp := le_of_not_gt q
      simp [upper,greater,smaller,inclusive,total,q,h.trans_le hp,hp] at *
      rw [ih]
      ring

omit [IsStrictOrderedRing R] in
theorem inclusive_low {p t : R} (h : t<p) (xs : List (Item R)) :
    inclusive t xs = inclusive t (smaller p xs) + inclusive p xs := by
  induction xs with
  | nil => simp [smaller,inclusive,total]
  | cons a xs ih =>
    by_cases q : a.density<p
    · by_cases s : t≤a.density
      · simp [smaller,inclusive,total,q,s,not_le_of_gt q] at *
        rw [ih]
        ring
      · simpa [smaller,inclusive,total,q,s,not_le_of_gt q] using ih
    · have hp := le_of_not_gt q
      simp [smaller,inclusive,total,q,(h.trans_le hp).le,hp] at *
      rw [ih]
      ring

/-- Only the linear selection primitive is abstract. Its pivot is a genuine
input density and both strict partitions have size at most half the input. -/
structure Median (R : Type*) [LT R] [DecidableLT R] where
  pick : List (Item R) → R
  charge : List (Item R) → ℕ
  unit : ℕ
  member : ∀ a xs, ∃ b ∈ a::xs, pick (a::xs) = b.density
  high : ∀ a xs, 2*((a::xs).filter fun b => decide (pick (a::xs) < b.density)).length ≤ xs.length+1
  low : ∀ a xs, 2*((a::xs).filter fun b => decide (b.density < pick (a::xs))).length ≤ xs.length+1
  charge_bound : ∀ xs, charge xs ≤ unit*xs.length

def threshold (m : Median R) (cap : R) : (xs : List (Item R)) → R × ℕ
  | [] => (0,0)
  | a::xs =>
    let p := m.pick (a::xs)
    let top := upper p (a::xs)
    let limit := inclusive p (a::xs)
    let w := m.charge (a::xs) + 8*(xs.length+1)
    if cap < top then
      let ans := threshold m cap (greater p (a::xs))
      (ans.1,w+ans.2)
    else if cap ≤ limit then (p,w)
    else
      let ans := threshold m (cap-limit) (smaller p (a::xs))
      (ans.1,w+ans.2)
termination_by xs => xs.length
decreasing_by
  · have hs := m.high a xs
    change 2*(greater (m.pick (a::xs)) (a::xs)).length ≤ xs.length+1 at hs
    simp_wf
    omega
  · have hs := m.low a xs
    change 2*(smaller (m.pick (a::xs)) (a::xs)).length ≤ xs.length+1 at hs
    simp_wf
    omega

def Threshold (cap : R) (xs : List (Item R)) (t : R) :=
  0 ≤ t ∧ upper t xs ≤ cap ∧
  ((t=0 ∧ total xs ≤ cap) ∨ ∃ a∈xs, t=a.density ∧ cap≤inclusive t xs)

theorem threshold_spec (m : Median R) (cap : R) (xs : List (Item R)) (hc : 0≤cap) (hg : Good xs) :
    Threshold cap xs (threshold m cap xs).1 := by
  cases xs with
  | nil => simp [threshold,Threshold,total,upper,greater,hc]
  | cons a xs =>
    rw [threshold]
    dsimp only
    let ys := a::xs
    let p := m.pick ys
    obtain ⟨b,hb,hp⟩ := m.member a xs
    have pb : 0 ≤ p := show 0 ≤ m.pick (a::xs) from hp.symm ▸ (hg b hb).2
    by_cases e : cap < upper p ys
    · rw [if_pos e]
      have h := threshold_spec m cap (greater p ys) hc (good_filter _ hg _)
      obtain ⟨hn, hu, origin⟩ := h
      rcases origin with ⟨_, mass⟩ | ⟨u,hu',eq,hinc⟩
      · exact (not_le_of_gt e mass).elim
      · have member := List.mem_filter.mp hu'
        have pt : p < (threshold m cap (greater p ys)).1 := eq.symm ▸ of_decide_eq_true member.2
        rw [above_high pt] at hu
        rw [inclusive_high pt] at hinc
        exact ⟨hn,hu,Or.inr ⟨u,member.1,eq,hinc⟩⟩
    · rw [if_neg e]
      by_cases end' : cap ≤ inclusive p ys
      · rw [if_pos end']
        exact ⟨pb,le_of_not_gt e,Or.inr ⟨b,hb,hp,end'⟩⟩
      · rw [if_neg end']
        let rem := cap-inclusive p ys
        have hcap : 0 ≤ rem := sub_nonneg.mpr (le_of_not_ge end')
        have h := threshold_spec m rem (smaller p ys) hcap (good_filter _ hg _)
        obtain ⟨hn,hu,origin⟩ := h
        rcases origin with ⟨eq,mass⟩ | ⟨u,hu',eq,hinc⟩
        · have enough : total ys ≤ cap := by
            rw [split_total p]
            exact le_sub_iff_add_le.mp mass
          exact ⟨hn,(upper_le_total _ _ hg).trans enough,Or.inl ⟨eq,enough⟩⟩
        · have member := List.mem_filter.mp hu'
          have pt : (threshold m rem (smaller p ys)).1 < p := eq.symm ▸ of_decide_eq_true member.2
          exact ⟨hn,by rw [above_low pt]; exact le_sub_iff_add_le.mp hu,
            Or.inr ⟨u,member.1,eq,by rw [inclusive_low pt]; exact sub_le_iff_le_add.mp hinc⟩⟩
termination_by xs.length
decreasing_by
  · have hs := m.high a xs
    change 2*(greater (m.pick (a::xs)) (a::xs)).length ≤ xs.length+1 at hs
    subst_vars
    simp_wf
    omega
  · have hs := m.low a xs
    change 2*(smaller (m.pick (a::xs)) (a::xs)).length ≤ xs.length+1 at hs
    subst_vars
    simp_wf
    omega

omit [IsStrictOrderedRing R] in
theorem threshold_linear (m : Median R) (cap : R) (xs : List (Item R)) :
    (threshold m cap xs).2 ≤ 2*(m.unit+8)*xs.length := by
  induction xs using (measure (List.length : List (Item R) → ℕ)).wf.induction generalizing cap with
  | _ xs recurse =>
    cases xs with
    | nil => simp [threshold]
    | cons a xs =>
      rw [threshold]
      dsimp only
      have pivotCharge := m.charge_bound (a::xs)
      by_cases e : cap < upper (m.pick (a::xs)) (a::xs)
      · rw [if_pos e]
        have hs := m.high a xs
        change 2*(greater (m.pick (a::xs)) (a::xs)).length ≤ xs.length+1 at hs
        have ih := recurse (greater (m.pick (a::xs)) (a::xs)) (by change _ < xs.length+1; omega) cap
        simp only [List.length_cons] at *
        have k := Nat.mul_le_mul_left (m.unit+8) hs
        nlinarith
      · rw [if_neg e]
        by_cases e' : cap ≤ inclusive (m.pick (a::xs)) (a::xs)
        · rw [if_pos e']
          simp only [List.length_cons] at *
          nlinarith
        · rw [if_neg e']
          have hs := m.low a xs
          change 2*(smaller (m.pick (a::xs)) (a::xs)).length ≤ xs.length+1 at hs
          have ih := recurse (smaller (m.pick (a::xs)) (a::xs)) (by change _ < xs.length+1; omega) (cap-inclusive (m.pick (a::xs)) (a::xs))
          simp only [List.length_cons] at *
          have k := Nat.mul_le_mul_left (m.unit+8) hs
          nlinarith

end CLRS.Greedy.Fractional
