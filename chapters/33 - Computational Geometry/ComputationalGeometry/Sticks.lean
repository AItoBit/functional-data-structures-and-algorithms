import ComputationalGeometry.Segments

namespace CLRS.ComputationalGeometry.Sticks

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Endpoints store projected position and height. Nonvertical sticks have
distinct projections of their endpoints. -/
structure Stick (K : Type) where
  a : Point K
  b : Point K
  ha : K
  hb : K
  nonvertical : a ≠ b

def parameter (s : Stick K) (p : Point K) : K :=
  if s.a.1 = s.b.1 then (p.2-s.a.2)/(s.b.2-s.a.2) else (p.1-s.a.1)/(s.b.1-s.a.1)

theorem parameter_segmentPoint (s : Stick K) (t : K) :
    parameter s (segmentPoint s.a s.b t) = t := by
  unfold parameter
  split
  · rename_i h
    have ne : s.b.2-s.a.2 ≠ 0 := by
      exact sub_ne_zero.mpr (fun e => s.nonvertical (Prod.ext h e.symm))
    change (s.a.2 + t*(s.b.2-s.a.2) - s.a.2)/(s.b.2-s.a.2) = t
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ ne]
  · rename_i h
    have ne : s.b.1-s.a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    change (s.a.1 + t*(s.b.1-s.a.1) - s.a.1)/(s.b.1-s.a.1) = t
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ ne]

def height (s : Stick K) (p : Point K) : K :=
  s.ha + parameter s p*(s.hb-s.ha)

def Above (s t : Stick K) : Prop :=
  ∃ p, OnSegment s.a s.b p ∧ OnSegment t.a t.b p ∧ height t p < height s p

/-- Literal parametric formulation of the three-dimensional relationship. -/
theorem above_parametric (s t : Stick K) :
    Above s t ↔ ∃ u v : K, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      segmentPoint s.a s.b u = segmentPoint t.a t.b v ∧
      t.ha+v*(t.hb-t.ha) < s.ha+u*(s.hb-s.ha) := by
  constructor
  · rintro ⟨p,⟨u,ulo,uhi,ue⟩,⟨v,vlo,vhi,ve⟩,above⟩
    refine ⟨u,v,ulo,uhi,vlo,vhi,ue.trans ve.symm,?_⟩
    unfold height at above
    rwa [← ue,parameter_segmentPoint,ue,← ve,parameter_segmentPoint] at above
  · rintro ⟨u,v,ulo,uhi,vlo,vhi,eq,above⟩
    refine ⟨segmentPoint s.a s.b u,segmentPoint_mem _ _ ulo uhi,⟨v,vlo,vhi,eq.symm⟩,?_⟩
    unfold height
    rw [parameter_segmentPoint,eq,parameter_segmentPoint]
    exact above

def denominator (s t : Stick K) : K := orient s.a s.b t.a - orient s.a s.b t.b

def crossingPoint (s t : Stick K) : Point K :=
  segmentPoint t.a t.b (orient s.a s.b t.a / denominator s t)

theorem unique_projection (s t : Stick K) (h : denominator s t ≠ 0)
    {p : Point K} (hs : OnSegment s.a s.b p) (ht : OnSegment t.a t.b p) :
    p = crossingPoint s t := by
  obtain ⟨v,_,_,rfl⟩ := ht
  have col := onSegment_collinear hs
  rw [orient_segmentPoint] at col
  have eq : v = orient s.a s.b t.a / denominator s t := by
    apply (eq_div_iff h).mpr
    unfold denominator
    linear_combination -col
  rw [crossingPoint,eq]

def aboveAt (s t : Stick K) (p : Point K) : Bool :=
  decide (orient s.a s.b p=0 ∧ InBox s.a s.b p ∧
    orient t.a t.b p=0 ∧ InBox t.a t.b p ∧ height t p < height s p)

theorem aboveAt_iff (s t : Stick K) (p : Point K) :
    aboveAt s t p = true ↔ OnSegment s.a s.b p ∧ OnSegment t.a t.b p ∧ height t p < height s p := by
  simp only [aboveAt,decide_eq_true_eq,onSegment_iff]
  tauto

theorem above_nonparallel (s t : Stick K) (h : denominator s t ≠ 0) :
    Above s t ↔ aboveAt s t (crossingPoint s t) = true := by
  rw [aboveAt_iff]
  constructor
  · rintro ⟨p,hs,ht,b⟩
    have eq := unique_projection s t h hs ht
    exact eq ▸ ⟨hs,ht,b⟩
  · exact fun h => ⟨_,h⟩

private theorem both_collinear (s t : Stick K) (para : denominator s t = 0)
    {p : Point K} (hs : OnSegment s.a s.b p) (ht : OnSegment t.a t.b p) :
    orient s.a s.b t.a=0 ∧ orient s.a s.b t.b=0 ∧
      orient t.a t.b s.a=0 ∧ orient t.a t.b s.b=0 := by
  have ab := sub_eq_zero.mp para
  have cd : orient t.a t.b s.a = orient t.a t.b s.b := by
    apply sub_eq_zero.mp
    unfold denominator at para
    unfold orient at para ⊢
    linear_combination -para
  obtain ⟨u,ulo,uhi,ue⟩ := hs
  obtain ⟨v,vlo,vhi,ve⟩ := ht
  have e := orient_segmentPoint s.a s.b t.a t.b v
  have f := orient_segmentPoint t.a t.b s.a s.b u
  rw [ve,onSegment_collinear (show OnSegment s.a s.b p from ⟨u,ulo,uhi,ue⟩),← ab] at e
  rw [ue,onSegment_collinear (show OnSegment t.a t.b p from ⟨v,vlo,vhi,ve⟩),← cd] at f
  have aa : orient s.a s.b t.a = 0 := by linear_combination -e
  have cc : orient t.a t.b s.a = 0 := by linear_combination -f
  exact ⟨aa,ab.symm.trans aa,cc,cd.symm.trans cc⟩

private def axis (which : Bool) (p : Point K) : K :=
  if which then p.1 else p.2

private theorem axis_point (which : Bool) (a b : Point K) (u : K) :
    axis which (segmentPoint a b u) = axis which a+u*(axis which b-axis which a) := by
  cases which <;> rfl

private theorem axis_between {s : Stick K} {p : Point K} (which : Bool)
    (h : OnSegment s.a s.b p) : Between (axis which s.a) (axis which s.b) (axis which p) := by
  cases which
  · exact (onSegment_box h).2
  · exact (onSegment_box h).1

private theorem on_axis_line {s : Stick K} {p : Point K} {which : Bool}
    (ne : axis which s.a ≠ axis which s.b) (col : orient s.a s.b p = 0)
    (bounds : Between (axis which s.a) (axis which s.b) (axis which p)) : OnSegment s.a s.b p := by
  cases which
  · exact onSegment_y ne col bounds
  · exact onSegment_x ne col bounds

private theorem both_axes {s t : Stick K} {which : Bool}
    (ne : axis which s.a ≠ axis which s.b) (u : orient s.a s.b t.a = 0)
    (v : orient s.a s.b t.b = 0) : axis which t.a ≠ axis which t.b := by
  intro eq
  apply t.nonvertical
  cases which with
  | false =>
    apply Prod.ext _ eq
    change t.a.2 = t.b.2 at eq
    change s.a.2 ≠ s.b.2 at ne
    unfold orient at u v
    rw [← eq] at v
    have prod : (s.b.2-s.a.2)*(t.a.1-t.b.1)=0 := by linear_combination v-u
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne.symm))
  | true =>
    apply Prod.ext eq
    change t.a.1 = t.b.1 at eq
    change s.a.1 ≠ s.b.1 at ne
    unfold orient at u v
    rw [← eq] at v
    have prod : (s.b.1-s.a.1)*(t.a.2-t.b.2)=0 := by linear_combination u-v
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne.symm))

private def slope (which : Bool) (s : Stick K) : K :=
  (s.hb-s.ha)/(axis which s.b-axis which s.a)

private theorem height_linear {s : Stick K} {p : Point K} {which : Bool}
    (ne : axis which s.a ≠ axis which s.b) (hp : OnSegment s.a s.b p) :
    height s p = s.ha+slope which s*(axis which p-axis which s.a) := by
  obtain ⟨u,_,_,rfl⟩ := hp
  unfold height slope
  rw [parameter_segmentPoint,axis_point,add_sub_cancel_left,div_mul_eq_mul_div]
  rw [mul_left_comm, ← mul_assoc, mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne.symm)]

private def pickMin (which : Bool) (p q : Point K) : Point K :=
  if axis which p ≤ axis which q then p else q
private def pickMax (which : Bool) (p q : Point K) : Point K :=
  if axis which p ≤ axis which q then q else p

private theorem pickMin_mem (which : Bool) (p q : Point K) :
    pickMin which p q = p ∨ pickMin which p q = q := by unfold pickMin; split <;> simp
private theorem pickMax_mem (which : Bool) (p q : Point K) :
    pickMax which p q = p ∨ pickMax which p q = q := by unfold pickMax; split <;> simp
private theorem pickMin_axis (which : Bool) (p q : Point K) :
    axis which (pickMin which p q) = min (axis which p) (axis which q) := by
  unfold pickMin
  split
  · rw [min_eq_left (by assumption)]
  · rw [min_eq_right (le_of_not_ge (by assumption))]
private theorem pickMax_axis (which : Bool) (p q : Point K) :
    axis which (pickMax which p q) = max (axis which p) (axis which q) := by
  unfold pickMax
  split
  · rw [max_eq_right (by assumption)]
  · rw [max_eq_left (le_of_not_ge (by assumption))]

private theorem parallel_endpoint (s t : Stick K) (para : denominator s t=0)
    (ab : Above s t) :
    aboveAt s t s.a = true ∨ aboveAt s t s.b = true ∨
    aboveAt s t t.a = true ∨ aboveAt s t t.b = true := by
  obtain ⟨p,hp,hq,better⟩ := ab
  obtain ⟨ta,tb,sa,sb⟩ := both_collinear s t para hp hq
  let which := if s.a.1=s.b.1 then false else true
  have nS : axis which s.a ≠ axis which s.b := by
    unfold which
    split
    · exact fun h => s.nonvertical (Prod.ext (by assumption) h)
    · assumption
  have nT := both_axes nS ta tb
  let lo := pickMax which (pickMin which s.a s.b) (pickMin which t.a t.b)
  let hi := pickMin which (pickMax which s.a s.b) (pickMax which t.a t.b)
  have hlo : axis which lo = max (min (axis which s.a) (axis which s.b))
      (min (axis which t.a) (axis which t.b)) := by
    dsimp only [lo]
    rw [pickMax_axis,pickMin_axis,pickMin_axis]
  have hhi : axis which hi = min (max (axis which s.a) (axis which s.b))
      (max (axis which t.a) (axis which t.b)) := by
    dsimp only [hi]
    rw [pickMin_axis,pickMax_axis,pickMax_axis]
  have low : axis which lo ≤ axis which p := by
    rw [hlo]
    exact max_le (axis_between which hp).1 (axis_between which hq).1
  have high : axis which p ≤ axis which hi := by
    rw [hhi]
    exact le_min (axis_between which hp).2 (axis_between which hq).2
  have memLo : lo=s.a ∨ lo=s.b ∨ lo=t.a ∨ lo=t.b := by
    rcases pickMax_mem which (pickMin which s.a s.b) (pickMin which t.a t.b) with e | e
    · change lo = _ at e
      rcases pickMin_mem which s.a s.b with f | f
      · exact Or.inl (e.trans f)
      · exact Or.inr (Or.inl (e.trans f))
    · change lo = _ at e
      rcases pickMin_mem which t.a t.b with f | f
      · exact Or.inr (Or.inr (Or.inl (e.trans f)))
      · exact Or.inr (Or.inr (Or.inr (e.trans f)))
  have memHi : hi=s.a ∨ hi=s.b ∨ hi=t.a ∨ hi=t.b := by
    rcases pickMin_mem which (pickMax which s.a s.b) (pickMax which t.a t.b) with e | e
    · change hi = _ at e
      rcases pickMax_mem which s.a s.b with f | f
      · exact Or.inl (e.trans f)
      · exact Or.inr (Or.inl (e.trans f))
    · change hi = _ at e
      rcases pickMax_mem which t.a t.b with f | f
      · exact Or.inr (Or.inr (Or.inl (e.trans f)))
      · exact Or.inr (Or.inr (Or.inr (e.trans f)))
  have shared (x : Point K) (mem : x=s.a ∨ x=s.b ∨ x=t.a ∨ x=t.b)
      (lowX : axis which lo ≤ axis which x) (hiX : axis which x ≤ axis which hi) :
      OnSegment s.a s.b x ∧ OnSegment t.a t.b x := by
    have bs : Between (axis which s.a) (axis which s.b) (axis which x) := by
      exact ⟨(le_max_left _ _).trans (hlo ▸ lowX), (hhi ▸ hiX).trans (min_le_left _ _)⟩
    have bt : Between (axis which t.a) (axis which t.b) (axis which x) := by
      exact ⟨(le_max_right _ _).trans (hlo ▸ lowX), (hhi ▸ hiX).trans (min_le_right _ _)⟩
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨onSegment_left _ _,on_axis_line nT sa bt⟩
    · exact ⟨onSegment_right _ _,on_axis_line nT sb bt⟩
    · exact ⟨on_axis_line nS ta bs,onSegment_left _ _⟩
    · exact ⟨on_axis_line nS tb bs,onSegment_right _ _⟩
  let difference (x : K) : K :=
    s.ha+slope which s*(x-axis which s.a)-(t.ha+slope which t*(x-axis which t.a))
  have describe (q : Point K) (hq₁ : OnSegment s.a s.b q) (hq₂ : OnSegment t.a t.b q) :
      height s q-height t q = difference (axis which q) := by
    rw [height_linear nS hq₁,height_linear nT hq₂]
  have test (q : Point K) (mem : q = s.a ∨ q = s.b ∨ q = t.a ∨ q = t.b)
      (hq₁ : OnSegment s.a s.b q) (hq₂ : OnSegment t.a t.b q)
      (pos : 0 < difference (axis which q)) :
      aboveAt s t s.a = true ∨ aboveAt s t s.b = true ∨
      aboveAt s t t.a = true ∨ aboveAt s t t.b = true := by
    have e := (aboveAt_iff s t q).mpr ⟨hq₁,hq₂,sub_pos.mp ((describe q hq₁ hq₂) ▸ pos)⟩
    rcases mem with rfl | rfl | rfl | rfl
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  have pos : 0 < difference (axis which p) := (describe p hp hq) ▸ sub_pos.mpr better
  rcases le_total (slope which s) (slope which t) with down | up
  · obtain ⟨hs,ht⟩ := shared lo memLo le_rfl (low.trans high)
    apply test lo memLo hs ht
    dsimp [difference] at pos ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr down) (sub_nonneg.mpr low)]
  · obtain ⟨hs,ht⟩ := shared hi memHi (low.trans high) le_rfl
    apply test hi memHi hs ht
    dsimp [difference] at pos ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr high)]

def aboveTest (s t : Stick K) : Bool :=
  if denominator s t = 0 then
    aboveAt s t s.a || aboveAt s t s.b || aboveAt s t t.a || aboveAt s t t.b
  else aboveAt s t (crossingPoint s t)

theorem aboveTest_correct (s t : Stick K) : aboveTest s t = true ↔ Above s t := by
  unfold aboveTest
  split
  · rename_i h
    have ofAt (p : Point K) (test : aboveAt s t p = true) : Above s t :=
      ⟨p,(aboveAt_iff s t p).mp test⟩
    simp only [Bool.or_eq_true]
    constructor
    · rintro (((a | b) | c) | d)
      · exact ofAt _ a
      · exact ofAt _ b
      · exact ofAt _ c
      · exact ofAt _ d
    · intro same
      rcases parallel_endpoint s t h same with a | b | c | d
      · exact Or.inl (Or.inl (Or.inl a))
      · exact Or.inl (Or.inl (Or.inr b))
      · exact Or.inl (Or.inr c)
      · exact Or.inr d
  · exact (above_nonparallel _ _ (by assumption)).symm

end CLRS.ComputationalGeometry.Sticks
