import ComputationalGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace CLRS.ComputationalGeometry.Sweep

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Endpoints of a nonvertical segment, normalized by x-coordinate. -/
structure Segment (K : Type) [LT K] where
  left : Point K
  right : Point K
  increasing : left.1 < right.1
  deriving DecidableEq

def Segment.Supports (s : Segment K) (x : K) : Prop := s.left.1 ≤ x ∧ x ≤ s.right.1

instance (s : Segment K) (x : K) : Decidable (s.Supports x) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Segment.slope (s : Segment K) : K := (s.right.2-s.left.2)/(s.right.1-s.left.1)

def Segment.height (s : Segment K) (x : K) : K := s.left.2+(x-s.left.1)*s.slope

theorem height_left (s : Segment K) : s.height s.left.1 = s.left.2 := by simp [Segment.height]

theorem height_right (s : Segment K) : s.height s.right.1 = s.right.2 := by
  unfold Segment.height Segment.slope
  field_simp [sub_ne_zero.mpr s.increasing.ne']

/-- Linear interpolation avoids continuity or a completeness assumption on the field. -/
theorem height_mix (s : Segment K) (x y u : K) :
    s.height (x+u*(y-x)) = s.height x+u*(s.height y-s.height x) := by
  unfold Segment.height
  ring

theorem support_mix {s : Segment K} {x y u : K} (hx : s.Supports x) (hy : s.Supports y)
    (hu : 0 ≤ u) (uu : u ≤ 1) : s.Supports (x+u*(y-x)) := by
  obtain ⟨hl,hr⟩ := hx
  obtain ⟨hl',hr'⟩ := hy
  constructor
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hl'),mul_nonneg (sub_nonneg.mpr uu) (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hr'),mul_nonneg (sub_nonneg.mpr uu) (sub_nonneg.mpr hr)]

def Meet (s t : Segment K) : Prop :=
  ∃ x, s.Supports x ∧ t.Supports x ∧ s.height x = t.height x

/-- The order on the sweep line is a total preorder when restricted to active segments. -/
def Below (x : K) (s t : Segment K) : Prop :=
  s.Supports x ∧ t.Supports x ∧ s.height x ≤ t.height x

theorem below_total {x : K} {s t : Segment K} (hs : s.Supports x) (ht : t.Supports x) :
    Below x s t ∨ Below x t s :=
  (le_total (s.height x) (t.height x)).imp (⟨hs,ht,·⟩) (⟨ht,hs,·⟩)

theorem below_trans {x : K} {s t u : Segment K} (hst : Below x s t) (htu : Below x t u) :
    Below x s u := ⟨hst.1,htu.2.1,hst.2.2.trans htu.2.2⟩

/-- Height numerator over the segment's positive horizontal span. -/
def Segment.heightNumerator (s : Segment K) (x : K) : K :=
  s.left.2*(s.right.1-s.left.1)+(x-s.left.1)*(s.right.2-s.left.2)

theorem height_numerator (s : Segment K) (x : K) :
    s.height x * (s.right.1-s.left.1) = s.heightNumerator x := by
  unfold Segment.height Segment.heightNumerator Segment.slope
  field_simp [sub_ne_zero.mpr s.increasing.ne']

/-- Exercise 33.2-2: compare nonvertical segments without division. -/
theorem height_le_iff_cross (s t : Segment K) (x : K) :
    s.height x ≤ t.height x ↔
      s.heightNumerator x * (t.right.1-t.left.1) ≤
        t.heightNumerator x * (s.right.1-s.left.1) := by
  rw [← height_numerator,← height_numerator,mul_assoc,mul_assoc,
    mul_comm (t.right.1-t.left.1)]
  exact (mul_le_mul_right (mul_pos (sub_pos.mpr s.increasing) (sub_pos.mpr t.increasing))).symm

/-- A reversal in height on a common slab gives an actual point of contact. -/
theorem meet_of_reversal {s t : Segment K} {x y : K}
    (xs : s.Supports x) (xt : t.Supports x) (ys : s.Supports y) (yt : t.Supports y)
    (low : s.height x ≤ t.height x) (high : t.height y ≤ s.height y) :
    Meet s t := by
  by_cases eq : s.height x = t.height x
  · exact ⟨x,xs,xt,eq⟩
  let a := t.height x-s.height x
  let b := s.height y-t.height y
  have ap : 0 < a := sub_pos.mpr (lt_of_le_of_ne low eq)
  have bp : 0 ≤ b := sub_nonneg.mpr high
  have dp : 0 < a+b := add_pos_of_pos_of_nonneg ap bp
  let u := a/(a+b)
  have hu : 0 ≤ u := div_nonneg ap.le dp.le
  have uu : u ≤ 1 := (div_le_one dp).mpr (le_add_of_nonneg_right bp)
  refine ⟨x+u*(y-x),support_mix xs ys hu uu,support_mix xt yt hu uu,?_⟩
  rw [height_mix,height_mix]
  have he : u*(a+b) = a := div_mul_cancel₀ _ dp.ne'
  dsimp only [a,b] at he
  linear_combination he

theorem height_strict_preserved {s t : Segment K} {x y : K}
    (xs : s.Supports x) (xt : t.Supports x) (ys : s.Supports y) (yt : t.Supports y)
    (low : s.height x ≤ t.height x) (clear : ¬ Meet s t) :
    s.height y < t.height y :=
  lt_of_not_ge (fun high => clear (meet_of_reversal xs xt ys yt low high))

theorem meet_symm {s t : Segment K} : Meet s t → Meet t s := by
  rintro ⟨x,hs,ht,e⟩
  exact ⟨x,ht,hs,e.symm⟩

theorem height_between_strict {s t : Segment K} {l x r : K}
    (lx : l ≤ x) (xr : x ≤ r) (hl : s.height l < t.height l)
    (hr : s.height r < t.height r) : s.height x < t.height x := by
  by_cases eq : l=r
  · have xeq : x=l := le_antisymm (xr.trans_eq eq.symm) lx
    rwa [xeq]
  · have pos : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (lx.trans xr) eq)
    let u := (x-l)/(r-l)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr lx) pos.le
    have uu : u ≤ 1 := (div_le_one pos).mpr (sub_le_sub_right xr _)
    have e : l+u*(r-l) = x := by
      dsimp [u]
      rw [div_mul_cancel₀ _ pos.ne']
      ring
    rw [← e,height_mix,height_mix]
    by_cases zero : u=0
    · simpa [zero] using hl
    have up : 0 < u := lt_of_le_of_ne hu (Ne.symm zero)
    nlinarith [mul_pos up (sub_pos.mpr hr),mul_nonneg (sub_nonneg.mpr uu) (sub_nonneg.mpr hl.le)]

def sharedLeft (s t : Segment K) : K := max s.left.1 t.left.1
def sharedRight (s t : Segment K) : K := min s.right.1 t.right.1

def meetTest (s t : Segment K) : Bool :=
  let l := sharedLeft s t
  let r := sharedRight s t
  decide (l ≤ r ∧
    ((s.height l ≤ t.height l ∧ t.height r ≤ s.height r) ∨
     (t.height l ≤ s.height l ∧ s.height r ≤ t.height r)))

theorem meetTest_correct (s t : Segment K) : meetTest s t = true ↔ Meet s t := by
  let l := sharedLeft s t
  let r := sharedRight s t
  have sl : s.left.1 ≤ l := le_max_left _ _
  have tl : t.left.1 ≤ l := le_max_right _ _
  have sr : r ≤ s.right.1 := min_le_left _ _
  have tr : r ≤ t.right.1 := min_le_right _ _
  unfold meetTest
  rw [decide_eq_true_eq]
  change (l ≤ r ∧ ((s.height l ≤ t.height l ∧ t.height r ≤ s.height r) ∨
     (t.height l ≤ s.height l ∧ s.height r ≤ t.height r))) ↔ Meet s t
  constructor
  · rintro ⟨lr,case1 | case2⟩
    · exact meet_of_reversal ⟨sl,lr.trans sr⟩ ⟨tl,lr.trans tr⟩
        ⟨sl.trans lr,sr⟩ ⟨tl.trans lr,tr⟩ case1.1 case1.2
    · exact meet_symm (meet_of_reversal ⟨tl,lr.trans tr⟩ ⟨sl,lr.trans sr⟩
        ⟨tl.trans lr,tr⟩ ⟨sl.trans lr,sr⟩ case2.1 case2.2)
  · rintro ⟨x,hs,ht,e⟩
    have lx : l ≤ x := max_le hs.1 ht.1
    have xr : x ≤ r := le_min hs.2 ht.2
    refine ⟨lx.trans xr,?_⟩
    by_cases h : s.height l ≤ t.height l
    · by_cases j : t.height r ≤ s.height r
      · exact Or.inl ⟨h,j⟩
      · have ll : t.height l ≤ s.height l := by
          apply le_of_not_gt
          intro lt
          exact (height_between_strict lx xr lt (lt_of_not_ge j)).ne e
        exact Or.inr ⟨ll,le_of_lt (lt_of_not_ge j)⟩
    · have h' := lt_of_not_ge h
      have j : s.height r ≤ t.height r := by
        apply le_of_not_gt
        intro lt
        exact (height_between_strict lx xr h' lt).ne e.symm
      exact Or.inr ⟨h'.le,j⟩

end CLRS.ComputationalGeometry.Sweep
