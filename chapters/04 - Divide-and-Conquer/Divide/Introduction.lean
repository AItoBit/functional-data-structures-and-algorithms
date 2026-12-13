import Divide.Theorem
import Divide.Applications
import Divide.Examples

/-! # The opening examples and one-sided recurrence inequalities

The linear search and equal splits take arbitrary tolls in the stated
asymptotic classes. In Figure 4.6 the linear work has only an upper bound.
The size inequality below allows some mass to be lost at each split. -/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide
open Master

/-- Linear search on an input shortened by one key at each call. -/
theorem linear_search {T f : Cost} (ht : positive T) (hn : nonnegative f)
    (hf : f =Θ[atTop] (fun _ => (1:ℝ)))
    (he : ∀ᶠ n in atTop, T n = T (n-1) + f n) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)) := by
  obtain ⟨C,hC,h⟩ := isBigO_iff'.mp hf.1
  obtain ⟨D,_,k⟩ := isBigO_iff'.mp hf.2
  have top : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n en
    omega
  refine Examples.by_increment (a:=1) (l:=C⁻¹) (u:=D) (f:=f) ht
    (cast_top.eventually_gt_atTop 0) top zero_le_one (by positivity) (by simpa using he) ?_
  filter_upwards [h,k,hn,eventually_ge_atTop 1] with n a b c d
  rw [Real.norm_of_nonneg c, norm_one, mul_one] at a
  rw [Real.norm_of_nonneg c, norm_one] at b
  rw [Nat.cast_sub d, Nat.cast_one, one_mul, sub_sub_cancel]
  exact ⟨by omega,c,(inv_mul_le_iff₀ hC).mpr (by simpa),b⟩

/-- Page 67. The two directions need only the corresponding inequality.
A common model with an exact recurrence supplies the comparison cost. -/
theorem half_inequalities {T f : Cost} {q : ℕ → ℕ} (s : Split 2 q) (ht : positive T)
    (hn : nonnegative f) (hf : f =Θ[atTop] (fun n : ℕ => (n:ℝ))) :
    ((∀ᶠ n in atTop, T n ≤ 2 * T (q n) + f n) →
      T =O[atTop] (fun n : ℕ => (n:ℝ) * lg n)) ∧
    ((∀ᶠ n in atTop, 2 * T (q n) + f n ≤ T n) →
      (fun n : ℕ => (n:ℝ) * lg n) =O[atTop] T) := by
  have r := model_rec s (show (1:ℝ) ≤ 2 by norm_num) hn
  have t := Applications.balancedHalves r hf
  constructor
  · intro step
    exact (Master.compare s zero_le_two ht.le r.cost step
      (r.eqn.mono fun _ e => e.ge) hn (isBigO_refl _ _)).trans_isTheta t
  · intro step
    exact t.symm.trans_isBigO (Master.compare s zero_le_two r.cost.le ht
      (r.eqn.mono fun _ e => e.le) step hn (isBigO_refl _ _))

namespace Trees

/-- Two subproblems of size at most two thirds each, with total size at
most the parent size. This version permits an arbitrary O(n) toll. -/
theorem shrinking_upper {X : Type*} {l : Filter X} {s T : X → ℝ}
    (hs : Tendsto s l atTop) (left right : X → X) {B C N : ℝ} (hb : 0 ≤ B)
    (hc : 0 < C) (hN : 1 ≤ N)
    (base : ∀ x, 1 ≤ s x → s x ≤ N → ‖T x‖ ≤ B)
    (step : ∀ x, N < s x →
      1 ≤ s (left x) ∧ 1 ≤ s (right x) ∧ s (left x) + s (right x) ≤ s x ∧
      s (left x) ≤ 2/3 * s x ∧ s (right x) ≤ 2/3 * s x ∧
      ‖T x‖ ≤ ‖T (left x)‖ + ‖T (right x)‖ + C * s x) :
    T =O[l] (fun x => s x * logb 2 (s x)) := by
  have hr : (0:ℝ) < 2/3 := by norm_num
  have hr' : (2:ℝ)/3 < 1 := by norm_num
  have hl : 0 < -logb 2 (2/3) := by
    simpa using logb_lt_logb (by norm_num : (1:ℝ) < 2) hr hr'
  let U := C / -logb 2 (2/3)
  have hu : 0 < U := div_pos hc hl
  have he : U * -logb 2 (2/3) = C := div_mul_cancel₀ _ hl.ne'
  have root (x : X) (hx : 1 ≤ s x) (hn : s x ≤ N) : ‖T x‖ ≤ s x * (B + U * logb 2 (s x)) := by
    have hh := logb_nonneg (by norm_num : (1:ℝ) < 2) hx
    exact (base x hx hn).trans ((le_mul_of_one_le_left hb hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hu.le hh))
        (zero_le_one.trans hx)))
  have bound (k : ℕ) (x : X) (hx : 1 ≤ s x) (hk : (2/3:ℝ)^k * s x ≤ N) :
      ‖T x‖ ≤ s x * (B + U * logb 2 (s x)) := by
    induction k generalizing x with
    | zero => exact root x hx (by simpa using hk)
    | succ k ih =>
      by_cases hn : s x ≤ N
      · exact root x hx hn
      obtain ⟨ha,hb',hsum,ha',hb'',cost⟩ := step x (lt_of_not_ge hn)
      let V := B + U * logb 2 (2/3 * s x)
      have hv : 0 ≤ V := add_nonneg hb (mul_nonneg hu.le
        (logb_nonneg (by norm_num) (ha.trans ha')))
      have child (y : X) (h : 1 ≤ s y) (hy : s y ≤ 2/3 * s x) : ‖T y‖ ≤ s y * V := by
        have hcast := zero_lt_one.trans_le h
        have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hcast hy
        have hnext : (2/3:ℝ)^k * s y ≤ N := by
          rw [pow_succ, mul_assoc] at hk
          exact (mul_le_mul_of_nonneg_left hy (pow_nonneg hr.le _)).trans hk
        exact (ih y h hnext).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hu.le)) hcast.le)
      refine cost.trans ((add_le_add (add_le_add (child _ ha ha') (child _ hb' hb'')) le_rfl).trans ?_)
      rw [← add_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_right hsum hv) le_rfl).trans ?_
      unfold V
      rw [logb_mul hr.ne' (zero_lt_one.trans_le hx).ne']
      linear_combination -(s x) * he
  apply IsBigO.of_bound (B+U)
  filter_upwards [hs.eventually_ge_atTop 1,
    ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp hs).eventually_ge_atTop 1] with x hx hlog
  change 1 ≤ logb 2 (s x) at hlog
  have hp := zero_lt_one.trans_le hx
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos (zero_lt_one.trans_le hN) hp) hr'
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (zero_le_one.trans hlog))]
  refine (bound k x hx ((lt_div_iff₀ hp).mp hk).le).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hb hlog) hp.le]

/-- Figure 4.6 on real input sizes with a bounded base interval. -/
theorem thirds_upper {T : ℝ → ℝ} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C)
    (base : ∀ x, 1 ≤ x → x ≤ 3 → ‖T x‖ ≤ B)
    (step : ∀ x, 3 < x → ‖T x - (T (x/3) + T (2*x/3))‖ ≤ C * x) :
    T =O[atTop] (fun x => x * logb 2 x) := by
  refine shrinking_upper (s:=id) tendsto_id (fun x => x/3) (fun x => 2*x/3)
    hb hc (by norm_num : (1:ℝ) ≤ 3) base ?_
  intro x hx
  change 3 < x at hx
  dsimp
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have t := step x hx
  have h := norm_add_le (T (x/3) + T (2*x/3)) (T x - (T (x/3) + T (2*x/3)))
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add (norm_add_le _ _) t)

/-- The integer example in the chapter notes. Both child sizes are
rounded down, and the total size may drop by one. -/
theorem floor_thirds {T f : Cost}
    (hf : f =O[atTop] (fun n : ℕ => (n:ℝ)))
    (step : ∀ᶠ n in atTop, T n = T (n/3) + T (2*n/3) + f n) :
    T =O[atTop] (fun n : ℕ => (n:ℝ) * logb 2 n) := by
  obtain ⟨C,hC,h⟩ := isBigO_iff'.mp hf
  obtain ⟨m,hm⟩ := (h.and step).exists_forall_of_atTop
  let N := m + 3
  obtain ⟨i,_,hi⟩ := (Finset.range (N+1)).exists_max_image (fun n => ‖T n‖) (by simp)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by unfold N; omega)
  refine shrinking_upper cast_top (fun n => n/3) (fun n => 2*n/3) (norm_nonneg (T i)) hC hn ?_ ?_
  · intro n _ hx
    have hu : n ≤ N := by exact_mod_cast hx
    exact hi n (Finset.mem_range.mpr (by omega))
  intro n hn'
  have hn₀ : m + 3 < n := by exact_mod_cast hn'
  obtain ⟨ht,he⟩ := hm n (by omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ht
  have ha : 3 * (↑(n / 3) : ℝ) ≤ 2 * n := by
    exact_mod_cast (show 3 * (n / 3) ≤ 2*n by omega)
  have hb : 3 * (↑(2*n / 3) : ℝ) ≤ 2 * n := by
    exact_mod_cast (show 3 * (2*n / 3) ≤ 2*n by omega)
  refine ⟨?_,?_,?_,by linarith,by linarith,?_⟩
  · exact_mod_cast (show 1 ≤ n/3 by omega)
  · exact_mod_cast (show 1 ≤ 2*n/3 by omega)
  · exact_mod_cast (show n/3 + 2*n/3 ≤ n by omega)
  · rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ht)

end Trees
end CLRS.Divide
