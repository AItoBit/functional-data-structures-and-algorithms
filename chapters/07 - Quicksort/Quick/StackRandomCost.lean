import Quick.StackRandom

namespace CLRS.Quick.Stack

open Core
variable {α : Type*} [LinearOrder α]

theorem runBy_budget (T : Tape) (shorter : Bool) (p r : ℕ) (A : Arr α) (frame peak cost : ℕ) :
    (runBy T shorter p r A frame peak cost).cost = cost + budget T p r A := by
  rw [runBy,budget]
  split
  · rename_i h
    let z := step T p r A
    have hz : Parted p z.1 r z.2 := (step_spec T p r A h.2.le).1
    have zp := hz.1
    have zr := hz.2.1
    dsimp only
    split
    · let B := runBy T shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      have bp := (runBy_spec T shorter (z.1+1) r (by omega) z.2
        (frame+1) (max peak (frame+1)) (cost+r-p)).2
      have agree : Agree p (z.1-1) B.out z.2 := fun i _ hi => bp.fixed (by omega)
      have be := runBy_budget T shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      change B.cost = cost+r-p + budget T (z.1+1) r z.2 at be
      change (runBy T shorter p (z.1-1) B.out frame B.depth B.cost).cost = _
      rw [runBy_budget T shorter p (z.1-1) B.out frame B.depth B.cost,be,
        budget_agree T p (z.1-1) B.out z.2 agree]
      change _ = cost+(r-p+budget T p (z.1-1) z.2+budget T (z.1+1) r z.2)
      omega
    · let B := runBy T shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      have bp := (runBy_spec T shorter p (z.1-1) h.1 z.2
        (frame+1) (max peak (frame+1)) (cost+r-p)).2
      have agree : Agree (z.1+1) r B.out z.2 := fun i hi _ => bp.fixed (by omega)
      have be := runBy_budget T shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      change B.cost = cost+r-p + budget T p (z.1-1) z.2 at be
      change (runBy T shorter (z.1+1) r B.out frame B.depth B.cost).cost = _
      rw [runBy_budget T shorter (z.1+1) r B.out frame B.depth B.cost,be,
        budget_agree T (z.1+1) r B.out z.2 agree]
      change _ = cost+(r-p+budget T p (z.1-1) z.2+budget T (z.1+1) r z.2)
      omega
  · simp
termination_by len p r
decreasing_by all_goals have := hz.1; have := hz.2.1; dsimp [z] at *; unfold len; omega

theorem quick_budget (T : Tape) (p r : ℕ) (A : Arr α) :
    (quick (fun p r _ => T p r) p r A).2.2 = budget T p r A := by
  rw [quick,budget]
  split
  · rename_i h
    let z := step T p r A
    have he : z = randomPartition p r A (select (fun p r _ => T p r) p r A h.2.le) := by
      simp [z,step,h.2.le]
    have hz : Parted p z.1 r z.2 := (step_spec T p r A h.2.le).1
    have zp := hz.1
    have zr := hz.2.1
    dsimp only
    rw [← he]
    let B := quick (fun p r _ => T p r) p (z.1-1) z.2
    have bp := (quick_correct (fun p r _ => T p r) p (z.1-1) z.2 h.1).1
    have eq : Agree (z.1+1) r B.1 z.2 := fun i hi _ => bp.fixed (by omega)
    change r-p+B.2.2+(quick (fun p r _ => T p r) (z.1+1) r B.1).2.2 = _
    rw [quick_budget T (z.1+1) r B.1,budget_agree T (z.1+1) r B.1 z.2 eq]
    change r-p+(quick (fun p r _ => T p r) p (z.1-1) z.2).2.2+budget T (z.1+1) r z.2 = _
    rw [quick_budget T p (z.1-1) z.2]
  · rfl
termination_by len p r
decreasing_by all_goals have := hz.1; have := hz.2.1; dsimp [z] at *; unfold len; omega

/-- Exercise 7-4(c). Comparison work agrees pointwise on every tape,
so also under any law on independently supplied pivots. -/
theorem smaller_cost_eq (T : Tape) (p r : ℕ) (A : Arr α) :
    (runBy T true p r A 1 1 0).cost = (quick (fun p r _ => T p r) p r A).2.2 := by
  rw [runBy_budget,quick_budget,Nat.zero_add]

theorem smallerBy_cap (T : Tape) (p r : ℕ) (A : Arr α) (frame peak cost cap : ℕ)
    (hp : peak ≤ cap) (hf : frame + Nat.log 2 (len p r) ≤ cap) :
    (runBy T true p r A frame peak cost).depth ≤ cap := by
  rw [runBy]
  split
  · rename_i h
    let z := step T p r A
    have hz := (step_spec T p r A h.2.le).1
    have zp : p ≤ z.1 := hz.1
    have zr : z.1 ≤ r := hz.2.1
    have hlog : Nat.log 2 (len p r) = Nat.log 2 (len p r / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by unfold len; omega)
    rw [hlog] at hf
    dsimp only
    split
    · rename_i e
      change smallRight true p z.1 r = true at e
      have l : r-z.1 < z.1-p := by simpa [smallRight] using e
      have hs : len (z.1+1) r ≤ len p r / 2 := by unfold len; omega
      have hl := Nat.log_mono_right (b:=2) hs
      let B := runBy T true (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      have bp : B.depth ≤ cap :=
        smallerBy_cap T (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p) cap
          (max_le hp (by omega)) (by omega)
      have ht : len p (z.1-1) ≤ len p r := by unfold len; omega
      have hh := Nat.log_mono_right (b:=2) ht
      exact smallerBy_cap T p (z.1-1) B.out frame B.depth B.cost cap bp (by omega)
    · rename_i e
      change ¬smallRight true p z.1 r = true at e
      have l : z.1-p ≤ r-z.1 := Nat.le_of_not_gt (by simpa [smallRight] using e)
      have hs : len p (z.1-1) ≤ len p r / 2 := by unfold len; omega
      have hl := Nat.log_mono_right (b:=2) hs
      let B := runBy T true p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      have bp : B.depth ≤ cap :=
        smallerBy_cap T p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p) cap
          (max_le hp (by omega)) (by omega)
      have ht : len (z.1+1) r ≤ len p r := by unfold len; omega
      have hh := Nat.log_mono_right (b:=2) ht
      exact smallerBy_cap T (z.1+1) r B.out frame B.depth B.cost cap bp (by omega)
  · exact hp
termination_by len p r
decreasing_by all_goals have := hz.1; have := hz.2.1; dsimp [z] at *; unfold len; omega

theorem smallerBy_depth (T : Tape) (p r : ℕ) (A : Arr α) :
    (runBy T true p r A 1 1 0).depth ≤ Nat.log 2 (len p r) + 1 := by
  apply smallerBy_cap <;> omega

end CLRS.Quick.Stack
