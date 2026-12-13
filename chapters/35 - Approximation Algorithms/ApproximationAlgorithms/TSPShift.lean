import ApproximationAlgorithms.TSPGap
import Mathlib.Tactic.Ring

namespace CLRS.ApproximationAlgorithms.TSP

variable {V R : Type} [DecidableEq V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Add one fixed constant to each non-loop edge. -/
def shift (c : V → V → R) (B : R) (u v : V) : R :=
  if u=v then 0 else c u v+B

theorem shift_metric (c : V → V → R) (B : R) (hb : 0 ≤ B)
    (sym : ∀ u v, c u v = c v u) (lim : ∀ u v, u≠v → 0 ≤ c u v ∧ c u v ≤ B) :
    MetricCost (shift c B) := by
  refine ⟨fun v => by simp [shift],fun u v => ?_,fun u v w => ?_⟩
  · by_cases eq : u=v
    · simp [eq,shift]
    · simp [shift,eq,Ne.symm eq,sym u v]
  · by_cases uv : u=v
    · subst v
      simp [shift]
    · by_cases vw : v=w
      · subst w
        simp [shift]
      · by_cases uw : u=w
        · subst w
          simp only [shift,if_true,if_neg uv,if_neg vw]
          linarith [(lim _ _ uv).1,(lim _ _ vw).1]
        · simp only [shift,if_neg uv,if_neg vw,if_neg uw]
          linarith [(lim _ _ uv).1,(lim _ _ vw).1,(lim _ _ uw).2]

theorem loop_free_open {u v : V} {xs : List V} (nd : (u::xs).Nodup) (endFresh : v ∉ u::xs) :
    UsesOnly (fun a b : V => decide (a≠b)) u v xs := by
  induction xs generalizing u with
  | nil => simpa [UsesOnly,ne_comm] using endFresh
  | cons x xs ih =>
    have fresh := (List.nodup_cons.mp nd).1
    have ne : u≠x := fun eq => fresh (by simp [eq])
    exact ⟨decide_eq_true ne,ih (List.nodup_cons.mp nd).2 (fun h => endFresh (by simp [h]))⟩

theorem loop_free_tour {r : V} {xs : List V} (nd : (r::xs).Nodup) (nonempty : xs≠[]) :
    UsesOnly (fun a b : V => decide (a≠b)) r r xs := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons x xs =>
    obtain ⟨h,hh⟩ := List.nodup_cons.mp nd
    have ne : r≠x := fun eq => h (by simp [eq])
    exact ⟨decide_eq_true ne,loop_free_open hh h⟩

theorem shift_cost (c : V → V → R) (B : R) (u v : V) (xs : List V)
    (h : UsesOnly (fun a b : V => decide (a≠b)) u v xs) :
    via (shift c B) u v xs = via c u v xs + (xs.length+1 : ℕ)*B := by
  induction xs generalizing u with
  | nil =>
    have ne : u≠v := of_decide_eq_true h
    simp [via,shift,ne]
  | cons x xs ih =>
    have ne : u≠x := of_decide_eq_true h.1
    simp only [via,shift,if_neg ne,ih x h.2,List.length_cons,Nat.cast_succ]
    ring

theorem shift_same_tour_order (c : V → V → R) (B : R)
    {r s : V} {xs ys : List V} (hn₂ : xs≠[]) (hn₃ : ys≠[]) (same : xs.length=ys.length)
    (h₁ : Tour r xs) (h₂ : Tour s ys) :
    via (shift c B) r r xs ≤ via (shift c B) s s ys ↔ via c r r xs ≤ via c s s ys := by
  rw [shift_cost _ _ _ _ _ (loop_free_tour h₁.1 hn₂),
    shift_cost _ _ _ _ _ (loop_free_tour h₂.1 hn₃),same,add_le_add_iff_right]

end CLRS.ApproximationAlgorithms.TSP
