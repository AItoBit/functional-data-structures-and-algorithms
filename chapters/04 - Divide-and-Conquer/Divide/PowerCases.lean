import Divide.Cases

/-! # Polynomial tolls on arbitrarily rounded sizes

These forms of Theorem 4.1 compare the branching factor directly with
the divisor raised to the toll exponent. The last two cases also work
for nonmonotone tolls bounded above and below by the specified rate. -/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Master
variable {a b d p : ℝ} {q : ℕ → ℕ} {T f g : Cost}

theorem Rec.leafCase (r : Rec a b q T f) (h : b^p < a) (hf : f =O[atTop] power p) :
    T =Θ[atTop] power (logb b a) := by
  have hh := (Real.lt_logb_iff_rpow_lt r.base (zero_lt_one.trans_le r.branches)).mpr h
  apply r.small (sub_pos.mpr hh)
  rwa [sub_sub_cancel]

theorem Rec.tieCase (r : Rec a b q T f) (h : b^p = a) (hf : f =Θ[atTop] power p) :
    T =Θ[atTop] (power p * lg) := by
  have e : logb b a = p := by
    rw [← h,Real.logb_rpow (zero_lt_one.trans r.base) r.base.ne']
  rw [← e] at hf ⊢
  exact r.equal hf

theorem Rec.superSolution (r : Rec a b q T f)
    (hg : positive g) (ht : f =Θ[atTop] g) (h : a < b^p)
    (hs : ∀ᶠ n in atTop, b^p * g (q n) ≤ g n) : T =Θ[atTop] g := by
  have ha := zero_lt_one.trans_le r.branches
  have hb := ha.trans h
  have hc := sub_pos.mpr ((div_lt_one hb).mpr h)
  refine ⟨compare r.toSplit ha.le r.cost.le hg (u := f) (v := fun n => (1-a/b^p) * g n)
    (r.eqn.mono fun _ k => k.le) ?_ ?_ ?_, ht.isBigO_symm.trans r.root⟩
  · filter_upwards [hs] with n hn
    have e := mul_le_mul_of_nonneg_left hn (div_pos ha hb).le
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne'] at e
    linarith
  · exact hg.mono fun _ k => (mul_pos hc k).le
  · exact ht.isBigO.const_mul_right hc.ne'

theorem Rec.rootCase (r : Rec a b q T f) (hp : 0 ≤ p) (h : a < b^p)
    (hf : f =Θ[atTop] power p) : T =Θ[atTop] power p := by
  obtain ⟨D,_,hs⟩ := r.shifts
  refine IsTheta.trans (r.superSolution (weight_pos (-D) p)
    (hf.trans (weight_theta _ _).symm) h ?_) (weight_theta _ _)
  filter_upwards [hs, ((shift_top (-D)).comp r.top).eventually_gt_atTop 0] with n hn hy
  exact upper_pow r.base hp hy hn.1

theorem Rec.rootLogCase (r : Rec a b q T f) (hp : 0 ≤ p) (h : a < b^p)
    (hf : f =Θ[atTop] (power p * lg)) : T =Θ[atTop] (power p * lg) := by
  obtain ⟨D,_,hs⟩ := r.shifts
  refine IsTheta.trans (r.superSolution (weightedLog_pos (-D) p)
    (hf.trans (weightedLog_theta _ _).symm) h ?_) (weightedLog_theta _ _)
  filter_upwards [hs, ((shift_top (-D)).comp r.top).eventually_gt_atTop 1,
    weight_pos (-D) p] with n hn hy hw
  exact (le_add_of_nonneg_right (mul_pos (log_pos r.base) hw).le).trans
    (log_upper_step r.base hp hy hn.1)

end CLRS.Divide.Master
