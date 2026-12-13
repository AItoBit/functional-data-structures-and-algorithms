import Prob.Retry

/-! # Extracting a fair bit from a biased source

Only the analysis knows p. Discard equal pairs. For either order of the
two different bits, return the first. -/

namespace CLRS.Prob.Biased
open Retry

def extract (xy : Bool × Bool) : Option Bool :=
  if xy.1 = xy.2 then none else some xy.1

def unbiased (n : ℕ) (trials : Fin n → Bool × Bool) := run extract n trials

noncomputable section
def toss (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p
def pair (p : ℝ) (xy : Bool × Bool) := toss p xy.1 * toss p xy.2

theorem pair_nonneg {p : ℝ} (h : 0 < p) (h' : p < 1) (xy : Bool × Bool) :
    0 ≤ pair p xy := by
  have pos (x : Bool) : 0 ≤ toss p x := by unfold toss; split <;> linarith
  exact mul_nonneg (pos _) (pos _)

theorem normalized (p : ℝ) : ∑ xy, pair p xy = 1 := by
  simp [pair,toss,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem accepted (p : ℝ) (x : Bool) :
    mass (pair p) extract (some x) = p * (1-p) := by
  cases x <;> simp [mass,extract,pair,toss,Fintype.sum_prod_type,Fintype.sum_bool,mul_comm]

theorem rejection (p : ℝ) :
    mass (pair p) extract none = p^2 + (1-p)^2 := by
  simp [mass,extract,pair,toss,Fintype.sum_prod_type,Fintype.sum_bool,sq]

theorem valid {p : ℝ} (h : 0 < p) (h' : p < 1) :
    0 ≤ mass (pair p) extract none ∧ mass (pair p) extract none < 1 := by
  rw [rejection]
  exact ⟨by positivity, by nlinarith [mul_pos h (sub_pos.mpr h')]⟩

/-- Exercise 5.1-3. Probability of each returned bit, almost sure
termination, and expected number of biased calls, counting both bits. -/
theorem unbiased_spec {p : ℝ} (h : 0 < p) (h' : p < 1) :
    (∀ x : Bool, HasSum (first (pair p) extract x) (1/2)) ∧
    HasSum (fun n => ∑ x, first (pair p) extract x n) 1 ∧
    HasSum (fun n : ℕ => 2 * ((n:ℝ)+1) * ∑ x, first (pair p) extract x n)
      (1 / (p * (1-p))) := by
  obtain ⟨hr,hl⟩ := valid h h'
  have e : 1 - mass (pair p) extract none = 2 * (p * (1-p)) := by rw [rejection]; ring
  have he : 1-p ≠ 0 := (sub_pos.mpr h').ne'
  refine ⟨?_,terminates _ _ (normalized p) hr hl,?_⟩
  · intro x
    have H := output _ _ hr hl x
    rw [accepted, e, show p*(1-p)/(2*(p*(1-p))) = 1/2 by field_simp; ring] at H
    exact H
  · have H := cost _ _ (normalized p) hr hl 2
    rw [e, Nat.cast_ofNat, show 2/(2*(p*(1-p))) = 1/(p*(1-p)) by field_simp] at H
    exact H

end
end CLRS.Prob.Biased
