import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact shortest and longest paths for ideal proportional splits -/
namespace CLRS.Quick.Proportional
open Real
noncomputable section

/-- False selects the shorter child; true selects the larger child. -/
def factor (α : ℝ) (b : Bool) : ℝ := if b then 1-α else α

def ratio (α : ℝ) (p : List Bool) := (p.map (factor α)).prod

def Stops (α n : ℝ) (p : List Bool) :=
  n * ratio α p ≤ 1 ∧ ∀ j < p.length, 1 < n * ratio α (p.take j)

def threshold (f n : ℝ) : ℕ := ⌈log n / -log f⌉₊

theorem threshold_le {f n : ℝ} (hf : 0 < f) (hf' : f < 1) (hn : 0 < n) (d : ℕ) :
    threshold f n ≤ d ↔ n*f^d ≤ 1 := by
  have H := log_neg hf hf'
  unfold threshold
  rw [Nat.ceil_le, div_le_iff₀ (neg_pos.mpr H),
    ← log_nonpos_iff (by positivity : 0 ≤ n*f^d), log_mul hn.ne' (by positivity),
    log_pow]
  constructor <;> intro e <;> linarith

theorem threshold_gt {f n : ℝ} (hf : 0 < f) (hf' : f < 1) (hn : 0 < n) (d : ℕ) :
    d < threshold f n ↔ 1 < n*f^d := by
  simpa only [not_le] using not_congr (threshold_le hf hf' hn d)

theorem ratio_bounds {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (p : List Bool) :
    α^p.length ≤ ratio α p ∧ ratio α p ≤ (1-α)^p.length := by
  induction p with
  | nil => simp [ratio]
  | cons b p ih =>
    have hβ : 0 ≤ 1-α := by linarith
    have H : α ≤ factor α b ∧ factor α b ≤ 1-α := by
      cases b <;> simp [factor] <;> linarith
    have hp : (0:ℝ) ≤ α^p.length := by positivity
    have hg : 0 ≤ ratio α p := hp.trans ih.1
    change α^(p.length+1) ≤ factor α b*ratio α p ∧
      factor α b*ratio α p ≤ (1-α)^(p.length+1)
    rw [pow_succ',pow_succ']
    exact ⟨mul_le_mul H.1 ih.1 hp (hα.le.trans H.1),mul_le_mul H.2 ih.2 hg hβ⟩

theorem ratio_const (α : ℝ) (b : Bool) (d : ℕ) :
    ratio α (List.replicate d b) = factor α b ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ]
    change factor α b * ratio α (List.replicate d b) = _
    rw [ih,pow_succ']

/-- Exercise 7.2-5. Every leaf depth lies between the two explicit
ceilings. Choosing the same side at each step attains both endpoints. -/
theorem leaf_depths {α n : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hn : 0 < n) :
    (∀ p, Stops α n p →
      threshold α n ≤ p.length ∧ p.length ≤ threshold (1-α) n) ∧
    ∃ p q, Stops α n p ∧ Stops α n q ∧
      p.length = threshold α n ∧ q.length = threshold (1-α) n := by
  have ha : α < 1 := by linarith
  have hb : 0 < 1-α := by linarith
  have hb' : 1-α < 1 := by linarith
  refine ⟨?_,?_⟩
  · intro p hp
    constructor
    · exact (threshold_le hα ha hn _).mpr
        ((mul_le_mul_of_nonneg_left (ratio_bounds hα hα' p).1 hn.le).trans hp.1)
    · by_contra! h
      let d := threshold (1-α) n
      have hh := hp.2 d h
      have pp := (ratio_bounds hα hα' (p.take d)).2
      rw [List.length_take,min_eq_left h.le] at pp
      have le := (mul_le_mul_of_nonneg_left pp hn.le).trans
        ((threshold_le hb hb' hn d).mp le_rfl)
      exact (not_lt_of_ge le) hh
  · have H (b : Bool) : 0 < factor α b ∧ factor α b < 1 := by
      cases b <;> simp [factor,hα,ha,hb,hb']
    have stop (b : Bool) : Stops α n (List.replicate (threshold (factor α b) n) b) := by
      obtain ⟨ho,hu⟩ := H b
      constructor
      · rw [ratio_const]
        exact (threshold_le ho hu hn _).mp le_rfl
      · intro j hj
        rw [List.length_replicate] at hj
        rw [List.take_replicate,min_eq_left hj.le,ratio_const]
        exact (threshold_gt ho hu hn j).mp hj
    exact ⟨_,_,by simpa [factor] using stop false,by simpa [factor] using stop true,
      List.length_replicate,List.length_replicate⟩

end
end CLRS.Quick.Proportional
