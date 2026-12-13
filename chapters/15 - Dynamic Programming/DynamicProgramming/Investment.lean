import DynamicProgramming.ResourceDP
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The pure-investment Bellman recurrence for Problem 15-10, together
with two explicitly stated fee conventions for split portfolios. -/
namespace CLRS.DynamicProgramming.Investment

open Resource Finset
open scoped BigOperators

structure Market (N : ℕ) where
  capital : ℚ
  sameFee : ℚ
  switchFee : ℚ
  rate : ℕ → Fin N → ℚ
  nonnegative : ∀ i j, 0 ≤ rate i j

namespace Market

def fee (c : Market N) (k j : Fin N) := if k = j then c.sameFee else c.switchFee

def flow (c : Market N) (i : ℕ) (k j : Fin N) (w : ℚ) :=
  (w - c.fee k j) * c.rate (i+1) j

def problem (c : Market N) : Problem N (Fin N) ℚ :=
  ⟨fun j => some (c.capital * c.rate 0 j),
   fun _ _ => (List.finRange N).map (fun j => (j,j)),
   fun i k _ j w => c.flow i k j w⟩

/-- After the first year, a route has one entry for each preceding year,
most recent first. The current last investment is a separate state. -/
inductive Route (c : Market N) : ℕ → Fin N → List (Fin N) → ℚ → Prop
  | first (j) : Route c 0 j [] (c.capital * c.rate 0 j)
  | next {i k j ks w} : Route c i k ks w → Route c (i+1) j (k::ks) (c.flow i k j w)

theorem flow_mono (c : Market N) (i : ℕ) (k j : Fin N) : Monotone (c.flow i k j) :=
  fun _ _ hw => mul_le_mul_of_nonneg_right (sub_le_sub_right hw _) (c.nonnegative _ _)

theorem problem_mono (c : Market N) (i k a j) : Monotone (c.problem.step i k a j) :=
  c.flow_mono i k j

theorem feasible_route (c : Market N) {i j as w} (h : c.problem.Feasible i j as w) :
    c.Route i j as w := by
  induction h with
  | @init j w he =>
    have e : c.capital * c.rate 0 j = w := Option.some.inj he
    subst w
    exact .first _
  | @extend i j k a as w he hf ih =>
    obtain ⟨l,hl,e⟩ := List.mem_map.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .next ih

theorem route_feasible (c : Market N) {i j as w} (h : c.Route i j as w) :
    c.problem.Feasible i j as w := by
  induction h with
  | first j => exact .init rfl
  | @next i k j ks w hr ih =>
    exact .extend (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩) ih

/-- Replacing a prefix by the best prefix ending in the same investment
cannot reduce the final wealth through the next year. -/
theorem optimal_substructure (c : Market N) {i k ks w} (h : c.Route i k ks w) (j : Fin N) :
    ∃ z, (c.problem.row i)[k] = some z ∧ c.Route i k z.1 z.2 ∧
      c.flow i k j w ≤ c.flow i k j z.2 := by
  obtain ⟨z,hz,hw⟩ := c.problem.row_complete c.problem_mono (c.route_feasible h)
  exact ⟨z,hz,c.feasible_route (c.problem.row_sound hz),c.flow_mono i k j hw⟩

/-- Return the investment sequence in reverse order, including the final
investment. extra = 9 corresponds to the problem's ten-year horizon. -/
def optimize (c : Market N) (extra : ℕ) : Option (List (Fin N) × ℚ) :=
  let frontier := c.problem.row extra
  best ((List.finRange N).map (fun j => frontier[j].map (fun w => (j::w.1,w.2))))

theorem optimize_sound (c : Market N) {i w} (h : c.optimize i = some w) :
    ∃ j ks, w.1 = j::ks ∧ c.Route i j ks w.2 := by
  obtain ⟨j,hj,hrow⟩ := List.mem_map.mp (best_sound h)
  obtain ⟨old,hold,he⟩ := Option.map_eq_some_iff.mp hrow
  subst w
  exact ⟨j,old.1,rfl,c.feasible_route (c.problem.row_sound hold)⟩

theorem optimize_complete (c : Market N) {i j ks w} (h : c.Route i j ks w) :
    ∃ z, c.optimize i = some z ∧ w ≤ z.2 := by
  obtain ⟨old,hold,hw⟩ := c.problem.row_complete c.problem_mono (c.route_feasible h)
  have he : some (j::old.1,old.2) ∈ (List.finRange N).map
      (fun j => ((c.problem.row i)[j]).map (fun w => (j::w.1,w.2))) :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,by rw [hold]; rfl⟩
  obtain ⟨z,hz,hbest⟩ := best_complete he
  exact ⟨z,hz,hw.trans hbest⟩

theorem optimize_optimal (c : Market N) {i w} (h : c.optimize i = some w) :
    (∃ j ks, w.1 = j::ks ∧ c.Route i j ks w.2) ∧
      ∀ j ks wealth, c.Route i j ks wealth → wealth ≤ w.2 := by
  refine ⟨c.optimize_sound h,?_⟩
  intro j ks wealth hf
  obtain ⟨z,hz,hw⟩ := c.optimize_complete hf
  rw [h] at hz
  cases hz
  exact hw

theorem quadratic_per_year (c : Market N) (i : ℕ) :
    c.problem.work i ≤ N + i * (N * (N+1)) := by
  apply Problem.work_bound
  intro k hk j
  simp [problem]

/-- Optional accounting restriction for markets that forbid borrowing
the transition fee. Positive returns prevent an insolvent prefix from
recovering to a nonnegative terminal wealth. -/
inductive Solvent (c : Market N) : ℕ → Fin N → List (Fin N) → ℚ → Prop
  | first (j) : 0 ≤ c.capital → Solvent c 0 j [] (c.capital * c.rate 0 j)
  | next {i k j ks w} : Solvent c i k ks w → c.fee k j ≤ w →
      Solvent c (i+1) j (k::ks) (c.flow i k j w)

theorem Route.solvent {c : Market N} (hc : 0 ≤ c.capital)
    (rates : ∀ i j, 0 < c.rate i j) (fees : ∀ k j, 0 ≤ c.fee k j)
    {i j ks w} (hr : c.Route i j ks w) (hw : 0 ≤ w) :
    c.Solvent i j ks w := by
  induction hr with
  | first j => exact .first j hc
  | @next i k j ks w hr ih =>
    have enough : c.fee k j ≤ w := by
      by_contra! h
      exact (not_lt_of_ge hw) (mul_neg_of_neg_of_pos (sub_neg_of_lt h) (rates _ _))
    exact .next (ih ((fees _ _).trans enough)) enough

theorem Solvent.toRoute {c : Market N} {i j ks w} (h : c.Solvent i j ks w) :
    c.Route i j ks w := by
  induction h with
  | first j h => exact .first j
  | next h enough ih => exact .next ih

theorem optimize_solvent (c : Market N) (hc : 0 ≤ c.capital)
    (rates : ∀ i j, 0 < c.rate i j) (fees : ∀ k j, 0 ≤ c.fee k j)
    {i w} (h : c.optimize i = some w) (nonnegative : 0 ≤ w.2) :
    (∃ j ks, w.1 = j::ks ∧ c.Solvent i j ks w.2) ∧
      ∀ j ks wealth, c.Solvent i j ks wealth → wealth ≤ w.2 := by
  obtain ⟨⟨j,ks,hpath,hr⟩,ho⟩ := c.optimize_optimal h
  exact ⟨⟨j,ks,hpath,hr.solvent hc rates fees nonnegative⟩,
    fun j ks w hf => ho j ks w hf.toRoute⟩


/-- Affine cash-flow law when a cohort endowed with share r of the
starting capital also pays share r of each of its fixed fees. -/
theorem proportionate_fee_step (c : Market N) (r w : ℚ) (i k j) :
    (r*w - r*c.fee k j) * c.rate (i+1) j = r*c.flow i k j w := by
  unfold flow
  ring

inductive Cohort (c : Market N) (share : ℚ) : ℕ → Fin N → List (Fin N) → ℚ → Prop
  | first (j) : Cohort c share 0 j [] (share*c.capital*c.rate 0 j)
  | next {i k j ks w} : Cohort c share i k ks w → Cohort c share (i+1) j (k::ks)
      ((w-share*c.fee k j)*c.rate (i+1) j)

theorem cohort_scaled (c : Market N) {share i j ks cash} (h : c.Cohort share i j ks cash) :
    ∃ w, c.Route i j ks w ∧ cash = share*w := by
  induction h with
  | first j => exact ⟨_, .first j, by ring⟩
  | @next i k j ks cash h ih =>
    obtain ⟨w,hr,rfl⟩ := ih
    exact ⟨_, .next hr,c.proportionate_fee_step _ _ _ _ _⟩

/-- Under initial-share fee allocation, a split portfolio is a combination
of funded cohorts. Putting all funds in an optimal pure route weakly
improves every such split strategy. -/
theorem concentration (c : Market N) {i bestRoute} (hbest : c.optimize i = some bestRoute)
    {C : Type*} [Fintype C] (share cash : C → ℚ) (target : C → Fin N)
    (prior : C → List (Fin N)) (hn : ∀ a, 0 ≤ share a)
    (hs : ∑ a, share a = 1) (hf : ∀ a, c.Cohort (share a) i (target a) (prior a) (cash a)) :
    ∑ a, cash a ≤ bestRoute.2 := by
  have hp := (c.optimize_optimal hbest).2
  calc
    _ ≤ ∑ a, share a * bestRoute.2 := by
      apply Finset.sum_le_sum
      intro a _
      obtain ⟨w,hr,hw⟩ := c.cohort_scaled (hf a)
      rw [hw]
      exact mul_le_mul_of_nonneg_left (hp _ _ _ hr) (hn a)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

/-- A capped policy must obey the limit at every return, not just at the
final year. With nonnegative fees this also bounds the next amount placed
into a single investment. -/
inductive Capped (c : Market N) (cap : ℚ) : ℕ → Fin N → List (Fin N) → ℚ → Prop
  | first (j) : c.capital ≤ cap → c.capital * c.rate 0 j ≤ cap →
      Capped c cap 0 j [] (c.capital * c.rate 0 j)
  | next {i k j ks w} : Capped c cap i k ks w → c.flow i k j w ≤ cap →
      Capped c cap (i+1) j (k::ks) (c.flow i k j w)

end Market

/-- Markets for the examples use rational rates so the calculations can be
checked by the kernel without floating-point arithmetic. -/
def capMarket : Market 2 where
  capital := 10000
  sameFee := 0
  switchFee := 1000
  rate i j := if i=0 then (if j=0 then 7/5 else 3/5) else if i=2 then 3 else 1
  nonnegative := by intro i j; split <;> (try split) <;> norm_num

theorem capped_counterexample :
    capMarket.Capped 15000 1 0 [0] 14000 ∧
    capMarket.Capped 15000 1 0 [1] 5000 ∧
    capMarket.Capped 15000 2 0 [0,1] 15000 ∧
    (∀ j, 15000 < capMarket.flow 1 0 j 14000) := by
  have a : capMarket.Capped 15000 0 0 [] 14000 := by
    have e := Market.Capped.first (c:=capMarket) (cap:=15000) (0 : Fin 2) (by decide +kernel)
      (by decide +kernel : capMarket.capital * capMarket.rate 0 0 ≤ 15000)
    have h : capMarket.capital * capMarket.rate 0 0 = 14000 := by decide +kernel
    rwa [h] at e
  have b : capMarket.Capped 15000 0 1 [] 6000 := by
    have e := Market.Capped.first (c:=capMarket) (cap:=15000) (1 : Fin 2) (by decide +kernel)
      (by decide +kernel : capMarket.capital * capMarket.rate 0 1 ≤ 15000)
    have h : capMarket.capital * capMarket.rate 0 1 = 6000 := by decide +kernel
    rwa [h] at e
  have u : capMarket.Capped 15000 1 0 [0] 14000 := by
    have e := Market.Capped.next (j:=0) a (by decide +kernel : capMarket.flow 0 0 0 14000 ≤ 15000)
    have h : capMarket.flow 0 0 0 14000 = 14000 := by decide +kernel
    rwa [h] at e
  have v : capMarket.Capped 15000 1 0 [1] 5000 := by
    have e := Market.Capped.next (j:=0) b (by decide +kernel : capMarket.flow 0 1 0 6000 ≤ 15000)
    have h : capMarket.flow 0 1 0 6000 = 5000 := by decide +kernel
    rwa [h] at e
  refine ⟨u,v,?_,by decide +kernel⟩
  have e := Market.Capped.next (j:=0) v (by decide +kernel : capMarket.flow 1 0 0 5000 ≤ 15000)
  have h : capMarket.flow 1 0 0 5000 = 15000 := by decide +kernel
  rwa [h] at e

theorem capped_prefix_row :
    (capMarket.problem.row 1)[(0 : Fin 2)] = some ([0],14000) := by decide +kernel

/-- Even dividing the higher prefix's cash across both investments cannot
save it in the next year. The maximum possible fee is 1,000, so at least
13,000 must be allocated. Both investments triple, making the two 15,000
limits jointly insufficient. -/
theorem high_prefix_cannot_split (a b : ℚ)
    (allocated : 13000 ≤ a+b) (leftCap : 3*a ≤ 15000) (rightCap : 3*b ≤ 15000) : False := by
  have hu := add_le_add leftCap rightCap
  have hl := mul_le_mul_of_nonneg_left allocated (by decide : (0:ℚ) ≤ 3)
  rw [mul_add] at hl
  have e := hl.trans hu
  norm_num at e

theorem Market.Capped.toRoute {c : Market N} {cap i j as w} (h : c.Capped cap i j as w) :
    c.Route i j as w := by
  induction h with
  | first j => exact .first j
  | next h hp ih => exact .next ih

theorem Market.Capped.upper {c : Market N} {cap i j as w} (h : c.Capped cap i j as w) :
    w ≤ cap := by
  cases h with
  | first _ _ hw => exact hw
  | next _ hw => exact hw

/-- The suboptimal prefix is part of an optimal capped pure strategy,
since its extension reaches the maximum allowed terminal holding. -/
theorem capped_prefix_failure :
    (∀ ks w, capMarket.Capped 15000 1 0 ks w → w ≤ 14000) ∧
    capMarket.Capped 15000 2 0 [0,1] 15000 ∧
    (∀ j ks w, capMarket.Capped 15000 2 j ks w → w ≤ 15000) := by
  refine ⟨?_,capped_counterexample.2.2.1,fun j ks w h => h.upper⟩
  intro ks w h
  obtain ⟨z,hz,hw⟩ := capMarket.problem.row_complete capMarket.problem_mono
    (capMarket.route_feasible h.toRoute)
  rw [capped_prefix_row] at hz
  cases hz
  exact hw

/-- A natural alternative convention is to debit a stay fee proportionally
to the *current* holdings. Returns within the stay year then act on the two
remaining amounts. This operation is not affine over initial cohorts. -/
def debitCurrent (fee : ℚ) (rates holdings : ℚ × ℚ) : ℚ × ℚ :=
  let total := holdings.1+holdings.2
  let scale := (total-fee)/total
  (holdings.1*scale*rates.1,holdings.2*scale*rates.2)

def splitMarket : Market 2 where
  capital := 10000
  sameFee := 500
  switchFee := 11000
  rate i j := if i=8 ∧ j=0 then 1/12 else if i=9 ∧ j=0 then 100 else 1
  nonnegative := by intro i j; split <;> (try split) <;> norm_num

def mixedStates : List (ℚ × ℚ) :=
  (List.range' 1 9).scanl
    (fun holdings i => debitCurrent splitMarket.sameFee
      (splitMarket.rate i 0,splitMarket.rate i 1) holdings) (5000,5000)

def mixedFinal := mixedStates.getLastD (0,0)

set_option maxRecDepth 8192 in
theorem pure_ten_year_optimum :
    ∃ z, splitMarket.optimize 9 = some z ∧ z.2 = 5500 := by
  have he : (splitMarket.optimize 9).isSome = true := by decide +kernel
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp he
  refine ⟨z,hz,?_⟩
  have hw : (splitMarket.optimize 9).map Prod.snd = some 5500 := by decide +kernel
  exact Option.some.inj (by simpa only [hz] using hw)

/-- With the wording's original capital and ten years, all nine pre-year
split balances can pay the stay fee. Every pure route earns at most 5,500,
and the current-balance split earns more. Thus the intended concentration
claim requires a convention such as initial-share allocation of fees. -/
theorem current_balance_counterexample :
    (∀ a ∈ mixedStates.take 9, splitMarket.sameFee ≤ a.1 + a.2) ∧
    ∀ j ks w, splitMarket.Route 9 j ks w → w < mixedFinal.1 + mixedFinal.2 := by
  constructor
  · decide +kernel
  · intro j ks w h
    obtain ⟨z,hz,hw⟩ := pure_ten_year_optimum
    have bound := (splitMarket.optimize_optimal hz).2 j ks w h
    rw [hw] at bound
    exact bound.trans_lt (by decide +kernel)

end CLRS.DynamicProgramming.Investment
