import ComputationalGeometry.SegmentExercises
import Mathlib.Data.List.Sort

namespace CLRS.ComputationalGeometry

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Rotate quadrants to the first quadrant for the proof of ordering. -/
def quarterTurn (i : ℕ) (u : Point K) : Point K :=
  match i with
  | 0 => u
  | 1 => (u.2,-u.1)
  | 2 => (-u.1,-u.2)
  | 3 => (-u.2,u.1)
  | _ => u

/-- The origin is a separate final class. Each other point belongs to
a half-open 90-degree sector in counterclockwise order from the positive x-axis. -/
def polarSector (u : Point K) : ℕ :=
  if 0 < u.1 then
    if 0 ≤ u.2 then 0 else 3
  else if 0 < u.2 then 1
  else if u.1 < 0 then 2
  else if u.2 < 0 then 3
  else 4

def polarSlope (u : Point K) : K :=
  let v := quarterTurn (polarSector u) u
  v.2/v.1

theorem polarSector_le_four (u : Point K) : polarSector u ≤ 4 := by
  unfold polarSector
  split_ifs <;> decide

theorem polarSector_origin {u : Point K} (h : polarSector u = 4) : u = (0,0) := by
  unfold polarSector at h
  split_ifs at h <;> try contradiction
  apply Prod.ext <;> dsimp only <;> linarith

theorem quarterTurn_x_pos (u : Point K) (h : polarSector u < 4) :
    0 < (quarterTurn (polarSector u) u).1 := by
  unfold polarSector at h ⊢
  split_ifs at h ⊢ <;> dsimp [quarterTurn] <;> linarith

theorem quarterTurn_cross (i : ℕ) (u v : Point K) :
    orient (0,0) (quarterTurn i u) (quarterTurn i v) = orient (0,0) u v := by
  rcases i with _|_|_|_|i <;> simp [quarterTurn,orient] <;> ring

/-- This comparison evaluates only the quadrant and a signed determinant. -/
def polarLE (u v : Point K) : Prop :=
  polarSector u < polarSector v ∨ polarSector u = polarSector v ∧ 0 ≤ orient (0,0) u v

instance (u v : Point K) : Decidable (polarLE u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem polarLE_sameSector {u v : Point K} (h : polarSector u = polarSector v) :
    (0 ≤ orient (0,0) u v) ↔ polarSlope u ≤ polarSlope v := by
  by_cases small : polarSector u < 4
  · have uPos := quarterTurn_x_pos u small
    have vPos := quarterTurn_x_pos v (h ▸ small)
    rw [← quarterTurn_cross (polarSector u),polarSlope,polarSlope,← h,div_le_div_iff₀ uPos (by rwa [h])]
    simp only [orient,sub_zero]
    rw [mul_comm (quarterTurn (polarSector u) u).2, mul_comm (quarterTurn (polarSector u) v).2]
    exact sub_nonneg
  · have e : polarSector u = 4 := by have := polarSector_le_four u; omega
    rw [polarSector_origin e,polarSector_origin (h.symm.trans e)]
    simp

theorem polarLE_iff_key (u v : Point K) :
    polarLE u v ↔ polarSector u < polarSector v ∨
      polarSector u = polarSector v ∧ polarSlope u ≤ polarSlope v := by
  unfold polarLE
  exact or_congr_right (and_congr_right (fun h => polarLE_sameSector h))

theorem polarLE_total (u v : Point K) : polarLE u v ∨ polarLE v u := by
  rw [polarLE_iff_key,polarLE_iff_key]
  rcases lt_trichotomy (polarSector u) (polarSector v) with lt | eq | gt
  · exact Or.inl (Or.inl lt)
  · rcases le_total (polarSlope u) (polarSlope v) with h | h
    · exact Or.inl (Or.inr ⟨eq,h⟩)
    · exact Or.inr (Or.inr ⟨eq.symm,h⟩)
  · exact Or.inr (Or.inl gt)

theorem polarLE_trans {u v w : Point K} (h : polarLE u v) (g : polarLE v w) : polarLE u w := by
  rw [polarLE_iff_key] at *
  rcases h with lt | ⟨eq,le⟩ <;> rcases g with gt | ⟨eq',le'⟩
  · exact Or.inl (lt.trans gt)
  · exact Or.inl (lt.trans_eq eq')
  · exact Or.inl (eq.trans_lt gt)
  · exact Or.inr ⟨eq.trans eq',le.trans le'⟩

def centered (o p : Point K) : Point K := (p.1-o.1,p.2-o.2)

def polarSort (o : Point K) (points : List (Point K)) : List (Point K) :=
  points.mergeSort (fun p q => decide (polarLE (centered o p) (centered o q)))

theorem polarSort_perm (o : Point K) (points : List (Point K)) :
    (polarSort o points).Perm points := List.mergeSort_perm _ _

theorem polarSort_sorted (o : Point K) (points : List (Point K)) :
    (polarSort o points).Pairwise (fun p q => polarLE (centered o p) (centered o q)) := by
  unfold polarSort
  have h := List.sorted_mergeSort
    (le := fun (p q : Point K) => decide (polarLE (centered o p) (centered o q)))
    (fun p q r hp hq => decide_eq_true (polarLE_trans (of_decide_eq_true hp) (of_decide_eq_true hq)))
    (fun p q => by simpa using polarLE_total (centered o p) (centered o q))
    points
  simpa only [decide_eq_true_eq] using h

end CLRS.ComputationalGeometry
