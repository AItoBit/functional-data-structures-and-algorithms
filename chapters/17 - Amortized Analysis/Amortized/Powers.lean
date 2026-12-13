import Amortized.Potential
import Mathlib.Data.Nat.Log

namespace CLRS.Amortized.Powers

structure State where
  done : ℕ
  phase : ℕ

def due (s : State) := 2^s.phase

def valid (s : State) := s.done < due s ∧ due s ≤ 2*s.done+1

def init : State := ⟨0,0⟩

def step (s : State) (_ : Unit) : State × ℕ :=
  if s.done+1 = due s then (⟨s.done+1,s.phase+1⟩,s.done+1)
  else (⟨s.done+1,s.phase⟩,1)

theorem init_valid : valid init := by simp [valid,init,due]

theorem step_valid (s : State) (h : valid s) : valid (step s ()).1 := by
  obtain ⟨before,credit⟩ := h
  by_cases q : s.done+1 = due s
  · rw [step,if_pos q]
    change s.done+1 < 2^(s.phase+1) ∧ 2^(s.phase+1) ≤ 2*(s.done+1)+1
    rw [pow_succ]
    unfold due at q
    omega
  · rw [step,if_neg q]
    exact ⟨by change s.done+1 < due s; omega, by change due s ≤ 2*(s.done+1)+1; omega⟩

theorem step_power (s : State) (h : valid s) :
    (∃ i : ℕ, s.done+1 = 2^i) ↔ s.done+1 = due s := by
  constructor
  · rintro ⟨i,hi⟩
    have low : s.done+1 ≤ due s := by have := h.1; omega
    by_contra hn
    have lt : 2^i < 2^s.phase := by unfold due at *; omega
    have il : i < s.phase := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
    have hb : 2^(i+1) ≤ due s := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [pow_succ,← hi] at hb
    have credit := h.2
    omega
  · exact fun he => ⟨s.phase,he⟩

/-- Aggregate bound: expensive operation charges sum to the growth of the
next threshold, and the number of cheap operations is at most the length. -/
theorem aggregate_with_threshold (s : State) (ops : List Unit) :
    (total step s ops).2 + due s ≤ ops.length + due (total step s ops).1 := by
  induction ops generalizing s with
  | nil => simp [total]
  | cons o ops ih =>
    cases o
    have h := ih (step s ()).1
    have one : (step s ()).2 + due s ≤ 1 + due (step s ()).1 := by
      unfold step
      split
      · rename_i eq
        change s.done+1+due s ≤ 1+2^(s.phase+1)
        rw [pow_succ]
        unfold due at *
        omega
      · change 1 + due s ≤ 1 + due s
        exact le_rfl
    change (step s ()).2 + (total step (step s ()).1 ops).2 + due s ≤
      (ops.length+1) + due (total step (step s ()).1 ops).1
    omega

theorem done_count (s : State) (ops : List Unit) :
    (total step s ops).1.done = s.done + ops.length := by
  induction ops generalizing s with
  | nil => simp [total]
  | cons o ops ih =>
    cases o
    have h : (step s ()).1.done = s.done+1 := by unfold step; split <;> rfl
    simp [total,ih,h]; omega

theorem valid_final (s : State) (h : valid s) (ops : List Unit) : valid (total step s ops).1 := by
  induction ops generalizing s with
  | nil => exact h
  | cons o ops ih =>
    cases o
    exact ih _ (step_valid s h)

theorem aggregate (ops : List Unit) : (total step init ops).2 ≤ 3 * ops.length := by
  have b := aggregate_with_threshold init ops
  have c := (valid_final init init_valid ops).2
  rw [done_count] at c
  simp [init,due] at *
  omega

def credit (s : State) : ℤ := 2 * (s.done : ℤ) + 1 - due s

theorem credit_nonnegative (s : State) (h : valid s) : 0 ≤ credit s := by
  have := h.2
  unfold credit
  omega

theorem step_account (s : State) :
    ((step s ()).2 : ℤ) + credit (step s ()).1 ≤ 3 + credit s := by
  unfold step
  split
  · rename_i q
    simp only [credit,due,pow_succ] at *
    omega
  · simp only [credit,due]
    omega

theorem amortized (s : State) (o : Unit) :
    charge credit step s o ≤ 3 := by
  cases o
  have := step_account s
  change ((step s ()).2 : ℤ) + credit (step s ()).1 - credit s ≤ 3
  omega

theorem potential_work (ops : List Unit) : (total step init ops).2 ≤ 3*ops.length :=
  bounded_work credit step 3 amortized init ops
    (by simpa [init,credit,due] using credit_nonnegative _ (valid_final init init_valid ops))

end CLRS.Amortized.Powers
