import ComputationalGeometry.ClosestMetrics
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

namespace CLRS.ComputationalGeometry.Closest

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev TaggedPoint (K : Type) := Bool × Point K

def leftEdge (cut d : K) (s : Bool) : K := if s then cut else cut-d

def InBox (cut low d : K) (a : TaggedPoint K) : Prop :=
  leftEdge cut d a.1 ≤ a.2.1 ∧ a.2.1 ≤ leftEdge cut d a.1+d ∧
  low ≤ a.2.2 ∧ a.2.2 ≤ low+d

/-- Split each side's square by its horizontal and vertical midlines, keeping
the original side bit even for points exactly on the dividing line. -/
def cell (cut low d : K) (a : TaggedPoint K) : Bool × Bool × Bool :=
  (a.1, decide (a.2.1 ≤ leftEdge cut d a.1+d/2), decide (a.2.2 ≤ low+d/2))

theorem same_half_interval {d low x y : K} (xl : low ≤ x) (xu : x ≤ low+d)
    (yl : low ≤ y) (yu : y ≤ low+d)
    (h : decide (x ≤ low+d/2) = decide (y ≤ low+d/2)) :
    -(d/2) ≤ x-y ∧ x-y ≤ d/2 := by
  by_cases hx : x ≤ low+d/2 <;> by_cases hy : y ≤ low+d/2
  · constructor <;> linarith
  · simp [hx,hy] at h
  · simp [hx,hy] at h
  · constructor <;> linarith

theorem same_cell_close {cut low d : K} (hd : 0 < d) {a b : TaggedPoint K}
    (ha : InBox cut low d a) (hb : InBox cut low d b) (h : cell cut low d a = cell cut low d b) :
    distanceSq a.2 b.2 < d^2 := by
  unfold cell at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨side,hx,hy⟩ := h
  unfold InBox at ha hb
  rw [← side] at hb hx
  have x := same_half_interval ha.1 ha.2.1 hb.1 hb.2.1 hx
  have y := same_half_interval ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2 hy
  have xx := sq_le_sq' x.1 x.2
  have yy := sq_le_sq' y.1 y.2
  have pos : 0 < d^2 := sq_pos_of_pos hd
  unfold distanceSq
  nlinarith only [xx,yy,pos]

theorem eight_points {cut low d : K} (hd : 0 < d) (xs : List (TaggedPoint K))
    (inside : ∀ a ∈ xs, InBox cut low d a)
    (sep : xs.Pairwise (fun a b => a.1=b.1 → d^2 ≤ distanceSq a.2 b.2)) :
    xs.length ≤ 8 := by
  have nc : (xs.map (cell cut low d)).Nodup := by
    change List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map,List.pairwise_iff_forall_sublist]
    intro a b sub eq
    have ain : a ∈ xs := sub.subset (by simp)
    have bin : b ∈ xs := sub.subset (by simp)
    have side : a.1=b.1 := congrArg (fun c : Bool × Bool × Bool => c.1) eq
    exact (not_lt_of_ge ((List.pairwise_iff_forall_sublist.mp sep sub) side))
      (same_cell_close hd (inside a ain) (inside b bin) eq)
  have length := nc.length_le_card
  simpa [Fintype.card_prod] using length

theorem seven_between {cut low d : K} (hd : 0 < d) (a b : TaggedPoint K)
    (middle : List (TaggedPoint K))
    (inside : ∀ c ∈ [a]++middle++[b], InBox cut low d c)
    (sep : ([a]++middle++[b]).Pairwise (fun a b => a.1=b.1 → d^2 ≤ distanceSq a.2 b.2)) :
    middle.length+1 ≤ 7 := by
  have h := eight_points hd _ inside sep
  simp at h
  omega

end CLRS.ComputationalGeometry.Closest
