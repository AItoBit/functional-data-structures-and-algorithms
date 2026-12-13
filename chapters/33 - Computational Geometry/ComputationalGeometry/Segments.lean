import ComputationalGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace CLRS.ComputationalGeometry

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def segmentPoint (a b : Point K) (t : K) : Point K :=
  (a.1 + t * (b.1-a.1), a.2 + t * (b.2-a.2))

def OnSegment (a b p : Point K) : Prop :=
  ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ segmentPoint a b t = p

theorem segmentPoint_mem (a b : Point K) {t : K} (lo : 0 ≤ t) (hi : t ≤ 1) :
    OnSegment a b (segmentPoint a b t) := ⟨t,lo,hi,rfl⟩

@[simp] theorem segmentPoint_zero (a b : Point K) : segmentPoint a b 0 = a := by
  apply Prod.ext <;> simp [segmentPoint]

@[simp] theorem segmentPoint_one (a b : Point K) : segmentPoint a b 1 = b := by
  apply Prod.ext <;> simp [segmentPoint]

@[simp] theorem segmentPoint_same (a : Point K) (t : K) : segmentPoint a a t = a := by
  apply Prod.ext <;> simp [segmentPoint]

theorem onSegment_left (a b : Point K) : OnSegment a b a :=
  ⟨0,le_rfl,zero_le_one,segmentPoint_zero _ _⟩

theorem onSegment_right (a b : Point K) : OnSegment a b b :=
  ⟨1,zero_le_one,le_rfl,segmentPoint_one _ _⟩

theorem onSegment_swap {a b p : Point K} : OnSegment a b p ↔ OnSegment b a p := by
  have rev (a b : Point K) (t : K) : segmentPoint b a (1-t) = segmentPoint a b t := by
    apply Prod.ext <;> dsimp [segmentPoint] <;> ring
  exact ⟨fun ⟨t,lo,hi,h⟩ => ⟨1-t,by linarith,by linarith,(rev _ _ _).trans h⟩,
    fun ⟨t,lo,hi,h⟩ => ⟨1-t,by linarith,by linarith,(rev _ _ _).trans h⟩⟩

def Between (a b x : K) : Prop := min a b ≤ x ∧ x ≤ max a b

def InBox (a b p : Point K) : Prop := Between a.1 b.1 p.1 ∧ Between a.2 b.2 p.2

instance (a b x : K) : Decidable (Between a b x) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b p : Point K) : Decidable (InBox a b p) := inferInstanceAs (Decidable (_ ∧ _))

theorem between_affine (a b : K) {t : K} (lo : 0 ≤ t) (hi : t ≤ 1) :
    Between a b (a+t*(b-a)) := by
  unfold Between
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
    constructor
    · nlinarith [mul_nonneg lo (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg lo (sub_nonneg.mpr h)]

theorem affine_parameter {a b x : K} (ne : b ≠ a) (h : Between a b x) :
    0 ≤ (x-a)/(b-a) ∧ (x-a)/(b-a) ≤ 1 := by
  unfold Between at h
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [min_eq_right lt.le,max_eq_left lt.le] at h
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h.2) (sub_nonpos.mpr lt.le),
      (div_le_iff_of_neg (sub_lt_zero.mpr lt)).mpr (by linarith [h.1])⟩
  · rw [min_eq_left gt.le,max_eq_right gt.le] at h
    exact ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr gt.le),
      (div_le_iff₀ (sub_pos.mpr gt)).mpr (by linarith [h.2])⟩

theorem orient_segmentPoint (a b c d : Point K) (t : K) :
    orient a b (segmentPoint c d t) = (1-t)*orient a b c+t*orient a b d := by
  unfold segmentPoint orient
  dsimp only
  ring

theorem orient_segment_zero (a b : Point K) (t : K) :
    orient a b (segmentPoint a b t) = 0 := by
  unfold segmentPoint orient
  dsimp only
  ring

theorem onSegment_collinear {a b p : Point K} (h : OnSegment a b p) :
    orient a b p = 0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  exact orient_segment_zero _ _ _

theorem onSegment_box {a b p : Point K} (h : OnSegment a b p) : InBox a b p := by
  obtain ⟨t,lo,hi,rfl⟩ := h
  exact ⟨between_affine _ _ lo hi,between_affine _ _ lo hi⟩

theorem onSegment_x {a b p : Point K} (ne : a.1 ≠ b.1) (col : orient a b p = 0)
    (bounds : Between a.1 b.1 p.1) : OnSegment a b p := by
  have nx := sub_ne_zero.mpr (Ne.symm ne)
  have t := affine_parameter (Ne.symm ne) bounds
  refine ⟨(p.1-a.1)/(b.1-a.1),t.1,t.2,?_⟩
  apply Prod.ext
  · change a.1 + (p.1-a.1)/(b.1-a.1)*(b.1-a.1) = p.1
    rw [div_mul_cancel₀ _ nx]
    ring
  · change a.2 + (p.1-a.1)/(b.1-a.1)*(b.2-a.2) = p.2
    field_simp [nx]
    unfold orient at col
    linear_combination -col

theorem onSegment_y {a b p : Point K} (ne : a.2 ≠ b.2) (col : orient a b p = 0)
    (bounds : Between a.2 b.2 p.2) : OnSegment a b p := by
  have ny := sub_ne_zero.mpr (Ne.symm ne)
  have t := affine_parameter (Ne.symm ne) bounds
  refine ⟨(p.2-a.2)/(b.2-a.2),t.1,t.2,?_⟩
  apply Prod.ext
  · change a.1 + (p.2-a.2)/(b.2-a.2)*(b.1-a.1) = p.1
    field_simp [ny]
    unfold orient at col
    linear_combination col
  · change a.2 + (p.2-a.2)/(b.2-a.2)*(b.2-a.2) = p.2
    rw [div_mul_cancel₀ _ ny]
    ring

theorem onSegment_iff {a b p : Point K} : OnSegment a b p ↔ orient a b p = 0 ∧ InBox a b p := by
  refine ⟨fun h => ⟨onSegment_collinear h,onSegment_box h⟩,?_⟩
  intro ⟨col,box⟩
  by_cases nx : a.1 = b.1
  · by_cases ny : a.2 = b.2
    · have h : b = a := Prod.ext nx.symm ny.symm
      subst b
      have ex : p.1 = a.1 := by simpa [Between,le_antisymm_iff] using And.comm.mp box.1
      have ey : p.2 = a.2 := by simpa [Between,le_antisymm_iff] using And.comm.mp box.2
      have e : p = a := Prod.ext ex ey
      subst p
      exact onSegment_left _ _
    · exact onSegment_y ny col box.2
  · exact onSegment_x nx col box.1

def Intersects (a b c d : Point K) : Prop :=
  ∃ p, OnSegment a b p ∧ OnSegment c d p

def Opposite (x y : K) : Prop := (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)
instance (x y : K) : Decidable (Opposite x y) := inferInstanceAs (Decidable (_ ∨ _))

def segmentsIntersect (a b c d : Point K) : Bool :=
  let d1 := orient c d a
  let d2 := orient c d b
  let d3 := orient a b c
  let d4 := orient a b d
  decide ((Opposite d1 d2 ∧ Opposite d3 d4) ∨
    (d1 = 0 ∧ InBox c d a) ∨ (d2 = 0 ∧ InBox c d b) ∨
    (d3 = 0 ∧ InBox a b c) ∨ (d4 = 0 ∧ InBox a b d))

private theorem opposite_ratio {x y : K} (h : Opposite x y) :
    x-y ≠ 0 ∧ 0 ≤ x/(x-y) ∧ x/(x-y) ≤ 1 := by
  rcases h with ⟨xp,yn⟩ | ⟨xn,yp⟩
  · have hh : 0 < x-y := by linarith
    exact ⟨hh.ne',div_nonneg xp.le hh.le,(div_le_iff₀ hh).mpr (by linarith)⟩
  · have hh : x-y < 0 := by linarith
    exact ⟨hh.ne,div_nonneg_of_nonpos xn.le hh.le,
      (div_le_iff_of_neg hh).mpr (by linarith)⟩

private theorem orient_balance (a b c d : Point K) :
    orient c d a - orient c d b = -(orient a b c - orient a b d) := by
  unfold orient
  ring

theorem straddles_intersect {a b c d : Point K}
    (h : Opposite (orient c d a) (orient c d b))
    (h' : Opposite (orient a b c) (orient a b d)) : Intersects a b c d := by
  have hs := opposite_ratio h
  have ht := opposite_ratio h'
  let s := orient c d a/(orient c d a-orient c d b)
  let t := orient a b c/(orient a b c-orient a b d)
  have eq : segmentPoint c d t = segmentPoint a b s := by
    have e := orient_balance a b c d
    unfold s t
    rw [e,div_neg_eq_neg_div]
    apply Prod.ext
    · dsimp [segmentPoint]
      field_simp [ht.1]
      unfold orient
      ring
    · dsimp [segmentPoint]
      field_simp [ht.1]
      unfold orient
      ring
  exact ⟨segmentPoint a b s,segmentPoint_mem _ _ hs.2.1 hs.2.2,⟨t,ht.2.1,ht.2.2,eq⟩⟩

private theorem weighted_zero {x y t : K} (lo : 0 < t) (hi : t < 1)
    (zero : (1-t)*x+t*y = 0) : Opposite x y ∨ (x=0 ∧ y=0) := by
  have hp : 0 < 1-t := by linarith
  rcases lt_trichotomy x 0 with xneg | xzero | xpos
  · left
    refine Or.inr ⟨xneg,?_⟩
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hp xneg,mul_nonpos_of_nonneg_of_nonpos lo.le h]
  · right
    refine ⟨xzero,?_⟩
    rw [xzero,mul_zero,zero_add] at zero
    exact (mul_eq_zero.mp zero).resolve_left lo.ne'
  · left
    refine Or.inl ⟨xpos,?_⟩
    by_contra! h
    linarith [mul_pos hp xpos,mul_nonneg lo.le h]

private theorem between_overlap {a b c d p : K} (hp : Between a b p) (hq : Between c d p) :
    Between c d a ∨ Between c d b ∨ Between a b c ∨ Between a b d := by
  have sorted (a b c d p : K) (ab : a ≤ b) (cd : c ≤ d)
      (hp : Between a b p) (hq : Between c d p) :
      Between c d a ∨ Between a b c := by
    unfold Between at *
    simp only [min_eq_left ab,max_eq_right ab,min_eq_left cd,max_eq_right cd] at *
    rcases le_total c a with ca | ac
    · exact Or.inl ⟨ca,hp.1.trans hq.2⟩
    · exact Or.inr ⟨ac,hq.1.trans hp.2⟩
  rcases le_total a b with ab | ba <;> rcases le_total c d with cd | dc
  · rcases sorted a b c d p ab cd hp hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have hq' : Between d c p := by simpa [Between,min_comm,max_comm] using hq
    rcases sorted a b d c p ab dc hp hq' with h | h
    · exact Or.inl (by simpa [Between,min_comm,max_comm] using h)
    · exact Or.inr (Or.inr (Or.inr h))
  · have hp' : Between b a p := by simpa [Between,min_comm,max_comm] using hp
    rcases sorted b a c d p ba cd hp' hq with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by simpa [Between,min_comm,max_comm] using h)))
  · have hp' : Between b a p := by simpa [Between,min_comm,max_comm] using hp
    have hq' : Between d c p := by simpa [Between,min_comm,max_comm] using hq
    rcases sorted b a d c p ba dc hp' hq' with h | h
    · exact Or.inr (Or.inl (by simpa [Between,min_comm,max_comm] using h))
    · exact Or.inr (Or.inr (Or.inr (by simpa [Between,min_comm,max_comm] using h)))

private theorem collinear_meet_endpoint {a b c d p : Point K}
    (hp : OnSegment a b p) (hq : OnSegment c d p)
    (c0 : orient a b c = 0) (d0 : orient a b d = 0)
    (a0 : orient c d a = 0) (b0 : orient c d b = 0) :
    OnSegment c d a ∨ OnSegment c d b ∨ OnSegment a b c ∨ OnSegment a b d := by
  by_cases cd : c = d
  · subst d
    obtain ⟨t,lo,hi,e⟩ := hq
    rw [segmentPoint_same] at e
    exact Or.inr (Or.inr (Or.inl (e.symm ▸ hp)))
  by_cases ab : a = b
  · subst b
    obtain ⟨t,lo,hi,e⟩ := hp
    rw [segmentPoint_same] at e
    exact Or.inl (e.symm ▸ hq)
  by_cases nx : a.1 ≠ b.1
  · have mx : c.1 ≠ d.1 := by
      intro eq
      apply cd
      apply Prod.ext eq
      have prod : (b.1-a.1)*(c.2-d.2)=0 := by
        unfold orient at c0 d0
        rw [← eq] at d0
        linear_combination c0-d0
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nx.symm))
    rcases between_overlap (onSegment_box hp).1 (onSegment_box hq).1 with h | h | h | h
    · exact Or.inl (onSegment_x mx a0 h)
    · exact Or.inr (Or.inl (onSegment_x mx b0 h))
    · exact Or.inr (Or.inr (Or.inl (onSegment_x nx c0 h)))
    · exact Or.inr (Or.inr (Or.inr (onSegment_x nx d0 h)))
  · have ny : a.2 ≠ b.2 := fun e => ab (Prod.ext (not_ne_iff.mp nx) e)
    have my : c.2 ≠ d.2 := by
      intro eq
      apply cd
      apply Prod.ext _ eq
      have prod : (b.2-a.2)*(c.1-d.1)=0 := by
        unfold orient at c0 d0
        rw [← eq] at d0
        linear_combination d0-c0
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ny.symm))
    rcases between_overlap (onSegment_box hp).2 (onSegment_box hq).2 with h | h | h | h
    · exact Or.inl (onSegment_y my a0 h)
    · exact Or.inr (Or.inl (onSegment_y my b0 h))
    · exact Or.inr (Or.inr (Or.inl (onSegment_y ny c0 h)))
    · exact Or.inr (Or.inr (Or.inr (onSegment_y ny d0 h)))

theorem intersects_characterization {a b c d : Point K} :
    Intersects a b c d ↔
      (Opposite (orient c d a) (orient c d b) ∧ Opposite (orient a b c) (orient a b d)) ∨
      OnSegment c d a ∨ OnSegment c d b ∨ OnSegment a b c ∨ OnSegment a b d := by
  constructor
  · rintro ⟨p,hp,hq⟩
    obtain ⟨s,slo,shi,es⟩ := hp
    obtain ⟨t,tlo,thi,et⟩ := hq
    rcases eq_or_lt_of_le slo with s0 | sp
    · have e : a = p := by simpa [← s0] using es
      exact Or.inr (Or.inl (e.symm ▸ (⟨t,tlo,thi,et⟩ : OnSegment c d p)))
    rcases eq_or_lt_of_le shi with s1 | sp'
    · have e : b = p := by simpa [s1] using es
      exact Or.inr (Or.inr (Or.inl (e.symm ▸ (⟨t,tlo,thi,et⟩ : OnSegment c d p))))
    rcases eq_or_lt_of_le tlo with t0 | tp
    · have e : c = p := by simpa [← t0] using et
      exact Or.inr (Or.inr (Or.inr (Or.inl (e.symm ▸ (⟨s,slo,shi,es⟩ : OnSegment a b p)))))
    rcases eq_or_lt_of_le thi with t1 | tp'
    · have e : d = p := by simpa [t1] using et
      exact Or.inr (Or.inr (Or.inr (Or.inr (e.symm ▸ (⟨s,slo,shi,es⟩ : OnSegment a b p)))))
    have z1 : (1-s)*orient c d a + s*orient c d b = 0 := by
      rw [← orient_segmentPoint,es,← et,orient_segment_zero]
    have z2 : (1-t)*orient a b c + t*orient a b d = 0 := by
      rw [← orient_segmentPoint,et,← es,orient_segment_zero]
    rcases weighted_zero sp sp' z1 with o1 | ⟨a0,b0⟩ <;>
      rcases weighted_zero tp tp' z2 with o2 | ⟨c0,d0⟩
    · exact Or.inl ⟨o1,o2⟩
    · have eq := orient_balance a b c d
      rw [c0,d0] at eq
      rcases o1 with h | h <;> linarith [h.1,h.2]
    · have eq := orient_balance a b c d
      rw [a0,b0] at eq
      rcases o2 with h | h <;> linarith [h.1,h.2]
    · exact Or.inr (collinear_meet_endpoint ⟨s,slo,shi,es⟩ ⟨t,tlo,thi,et⟩ c0 d0 a0 b0)
  · rintro (⟨h,h'⟩ | h | h | h | h)
    · exact straddles_intersect h h'
    · exact ⟨a,onSegment_left _ _,h⟩
    · exact ⟨b,onSegment_right _ _,h⟩
    · exact ⟨c,h,onSegment_left _ _⟩
    · exact ⟨d,h,onSegment_right _ _⟩

theorem segmentsIntersect_iff (a b c d : Point K) :
    segmentsIntersect a b c d = true ↔ Intersects a b c d := by
  rw [intersects_characterization]
  simp only [segmentsIntersect,decide_eq_true_eq,onSegment_iff]

end CLRS.ComputationalGeometry
