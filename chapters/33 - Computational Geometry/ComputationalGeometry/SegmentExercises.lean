import ComputationalGeometry.Segments
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace CLRS.ComputationalGeometry

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The order of the cross-product arguments used in DIRECTION in the text. -/
def direction (a b p : Point K) : K :=
  (p.1-a.1)*(b.2-a.2)-(p.2-a.2)*(b.1-a.1)

theorem direction_eq (a b p : Point K) : direction a b p = -orient a b p := by
  unfold direction orient
  ring

theorem direction_left (a b p : Point K) :
    direction a b p < 0 ↔ 0 < orient a b p := by rw [direction_eq]; constructor <;> intro h <;> linarith

/-- Checking only the horizontal coordinate misses vertical out-of-range points. -/
theorem vertical_counterexample :
    let a : Point ℚ := (0,0)
    let b : Point ℚ := (0,1)
    let p : Point ℚ := (0,2)
    orient a b p = 0 ∧ Between a.1 b.1 p.1 ∧ ¬ OnSegment a b p := by
  dsimp only
  rw [onSegment_iff]
  norm_num [orient,Between,InBox]

def RightRay (o p : Point K) : Prop := o.1 ≤ p.1 ∧ p.2 = o.2

def rayEnd (o a b : Point K) : Point K :=
  (max o.1 (max a.1 b.1),o.2)

theorem ray_reduction (o a b : Point K) :
    (∃ p, RightRay o p ∧ OnSegment a b p) ↔ Intersects o (rayEnd o a b) a b := by
  have bound : o.1 ≤ (rayEnd o a b).1 := le_max_left _ _
  constructor
  · rintro ⟨p,⟨px,py⟩,hp⟩
    refine ⟨p,onSegment_iff.mpr ⟨?_,⟨?_,?_⟩⟩,hp⟩
    · simp [orient,rayEnd,py]
    · unfold Between
      rw [min_eq_left bound,max_eq_right bound]
      exact ⟨px,(onSegment_box hp).1.2.trans (le_max_right _ _)⟩
    · simp [Between,rayEnd,py]
  · rintro ⟨p,hp,hq⟩
    have box := onSegment_box hp
    have bx := box.1
    have byy := box.2
    unfold Between at bx byy
    rw [min_eq_left bound] at bx
    have y : p.2 = o.2 := by
      exact le_antisymm (by simpa [rayEnd] using byy.2) (by simpa [rayEnd] using byy.1)
    exact ⟨p,⟨bx.1,y⟩,hq⟩

def rayIntersects (o a b : Point K) : Bool :=
  segmentsIntersect o (rayEnd o a b) a b

theorem rayIntersects_iff (o a b : Point K) :
    rayIntersects o a b = true ↔ ∃ p, RightRay o p ∧ OnSegment a b p :=
  (segmentsIntersect_iff _ _ _ _).trans (ray_reduction _ _ _).symm

/-- Count a nonhorizontal edge at its lower endpoint, but not at its upper
endpoint. Boundary points are classified separately. -/
def HalfOpenHeight (o a b : Point K) : Prop :=
  min a.2 b.2 ≤ o.2 ∧ o.2 < max a.2 b.2

def HalfOpenHit (o a b : Point K) : Prop :=
  HalfOpenHeight o a b ∧ ∃ p, OnSegment a b p ∧ p.2 = o.2 ∧ o.1 < p.1

def upCrossing (o a b : Point K) : Bool :=
  decide (a.2 ≤ o.2 ∧ o.2 < b.2 ∧ 0 < orient a b o)

def halfOpenCrossing (o a b : Point K) : Bool :=
  if a.2 ≤ b.2 then upCrossing o a b else upCrossing o b a

private theorem intersection_height_eq (o a b p : Point K)
    (col : orient a b p = 0) (height : p.2 = o.2) :
    orient a b o = (b.2-a.2)*(p.1-o.1) := by
  unfold orient at *
  rw [height] at col
  linear_combination col

theorem upCrossing_correct (o a b : Point K) (h : a.2 ≤ b.2) :
    upCrossing o a b = true ↔ HalfOpenHit o a b := by
  unfold upCrossing HalfOpenHit HalfOpenHeight
  simp only [decide_eq_true_eq,min_eq_left h,max_eq_right h]
  constructor
  · rintro ⟨lo,hi,positive⟩
    have dy : 0 < b.2-a.2 := sub_pos.mpr (lo.trans_lt hi)
    have interval : Between a.2 b.2 o.2 := by
      simp only [Between,min_eq_left h,max_eq_right h]
      exact ⟨lo,hi.le⟩
    let t := (o.2-a.2)/(b.2-a.2)
    let p := segmentPoint a b t
    have bounds := affine_parameter (sub_ne_zero.mp dy.ne') interval
    have hp : OnSegment a b p := segmentPoint_mem a b bounds.1 bounds.2
    have y : p.2 = o.2 := by
      change a.2+(o.2-a.2)/(b.2-a.2)*(b.2-a.2) = o.2
      rw [div_mul_cancel₀ _ dy.ne']
      ring
    have eq := intersection_height_eq o a b p (onSegment_collinear hp) y
    rw [eq] at positive
    have x : o.1 < p.1 := by
      by_contra! order
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos dy.le (sub_nonpos.mpr order))) positive
    exact ⟨⟨lo,hi⟩,p,hp,y,x⟩
  · rintro ⟨⟨lo,hi⟩,p,hp,y,x⟩
    refine ⟨lo,hi,?_⟩
    rw [intersection_height_eq o a b p (onSegment_collinear hp) y]
    exact mul_pos (sub_pos.mpr (lo.trans_lt hi)) (sub_pos.mpr x)

theorem HalfOpenHit.swap {o a b : Point K} : HalfOpenHit o a b ↔ HalfOpenHit o b a := by
  unfold HalfOpenHit HalfOpenHeight
  simp only [min_comm a.2 b.2,max_comm a.2 b.2]
  constructor
  · rintro ⟨h,p,hp,py,px⟩
    exact ⟨h,p,onSegment_swap.mp hp,py,px⟩
  · rintro ⟨h,p,hp,py,px⟩
    exact ⟨h,p,onSegment_swap.mp hp,py,px⟩

theorem halfOpenCrossing_correct (o a b : Point K) :
    halfOpenCrossing o a b = true ↔ HalfOpenHit o a b := by
  unfold halfOpenCrossing
  split
  · exact upCrossing_correct _ _ _ (by assumption)
  · exact (upCrossing_correct _ _ _ (le_of_not_ge (by assumption))).trans HalfOpenHit.swap

/-- A horizontal side never contributes to the half-open crossing count. -/
theorem halfOpenCrossing_horizontal (o a b : Point K) (h : a.2 = b.2) :
    halfOpenCrossing o a b = false := by
  cases eq : halfOpenCrossing o a b
  · rfl
  exfalso
  have both := (halfOpenCrossing_correct o a b).mp eq
  have hh := both.1
  simp only [HalfOpenHeight,h,min_self,max_self] at hh
  exact not_lt_of_ge hh.1 hh.2

theorem halfOpenCrossing_swap (o a b : Point K) :
    halfOpenCrossing o a b = halfOpenCrossing o b a := by
  apply Bool.eq_iff_iff.mpr
  rw [halfOpenCrossing_correct,halfOpenCrossing_correct]
  exact HalfOpenHit.swap

/-- At a rightward vertex, the adjacent edge contributes exactly when it rises
away from the vertex. Horizontal sides never contribute. -/
theorem halfOpenCrossing_vertex {o a b : Point K} (height : a.2 = o.2) (right : o.1 < a.1) :
    halfOpenCrossing o a b = true ↔ a.2 < b.2 := by
  rw [halfOpenCrossing_correct]
  constructor
  · intro h
    by_contra! order
    have impossible := h.1.2
    rw [max_eq_left order,← height] at impossible
    exact (lt_irrefl _ impossible)
  · intro up
    refine ⟨⟨?_,?_⟩,a,onSegment_left _ _,height,right⟩
    · simp [← height,min_eq_left up.le]
    · simpa [← height,max_eq_right up.le] using up

theorem vertex_parity {o a b c : Point K} (height : a.2 = o.2) (right : o.1 < a.1) :
    ((halfOpenCrossing o b a).toNat + (halfOpenCrossing o a c).toNat) % 2 = 1 ↔
      (a.2 < b.2 ∧ ¬ a.2 < c.2) ∨ (¬ a.2 < b.2 ∧ a.2 < c.2) := by
  rw [halfOpenCrossing_swap o b a]
  have first := halfOpenCrossing_vertex (a:=a) (b:=b) height right
  have second := halfOpenCrossing_vertex (a:=a) (b:=c) height right
  cases h₁ : halfOpenCrossing o a b <;> cases h₂ : halfOpenCrossing o a c <;>
    simp_all

end CLRS.ComputationalGeometry
