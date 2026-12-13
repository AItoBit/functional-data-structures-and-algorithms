import VEB.ProtoNeighbor
import VEB.ProtoCounted

namespace CLRS.VEB.Proto

theorem width_pow (h : ℕ) : width h = 2^(2^h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [width,ih]
    rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]

/-- Visits count recursive tree calls. Slot lookup, arithmetic on a key,
and tests on leaf bits have unit charge in this model. -/
def memberVisits (h : ℕ) := h+1

def extremeVisits (d : Bool) : {h : ℕ} → Tree h → ℕ
  | 0, _ => 1
  | _+1, (s,cs) =>
    1 + extremeVisits d s +
      ((extreme d s).map fun i => extremeVisits d (cs i)).getD 0

def neighborVisits (d : Bool) : {h : ℕ} → Tree h → Fin (width h) → ℕ
  | 0, _, _ => 1
  | _+1, (s,cs), x =>
    let c := cs (hi x)
    1 + neighborVisits d c (lo x) +
      (match neighbor d c (lo x) with
      | some _ => 0
      | none => neighborVisits d s (hi x) +
        ((neighbor d s (hi x)).map fun i => extremeVisits d (cs i)).getD 0)

def allBranches : ℕ → ℕ
  | 0 => 1
  | h+1 => 1+2*allBranches h

theorem allBranches_closed (h : ℕ) : allBranches h + 1 = 2^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [allBranches,Nat.pow_succ _ (h+1)]
    omega

theorem extremeVisits_bound (d : Bool) (p : Tree h) : extremeVisits d p ≤ allBranches h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases p with ⟨s,cs⟩
    have sb := ih s
    cases e : extreme d s with
    | none => simp [extremeVisits,e,allBranches]; omega
    | some i =>
      have cb := ih (cs i)
      simp [extremeVisits,e,allBranches]
      omega

def full : (h : ℕ) → Tree h
  | 0 => (true,true)
  | h+1 => (full h,fun _ => full h)

theorem extreme_full_ne (d : Bool) (h : ℕ) : extreme d (full h) ≠ none := by
  induction h with
  | zero => cases d <;> decide
  | succ h ih =>
    change (extreme d (full h)).bind (fun i => (extreme d (full h)).map (combine i)) ≠ none
    cases e : extreme d (full h)
    · contradiction
    · simp [e]

theorem extremeVisits_worst (d : Bool) (h : ℕ) : extremeVisits d (full h) = allBranches h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases e : extreme d (full h) with
    | none => exact (extreme_full_ne d h e).elim
    | some i =>
      change 1 + extremeVisits d (full h) +
          ((extreme d (full h)).map fun _ => extremeVisits d (full h)).getD 0 = 1+2*allBranches h
      rw [e]
      change 1 + extremeVisits d (full h) + extremeVisits d (full h) = _
      rw [ih]
      omega

theorem neighborVisits_bound (d : Bool) (p : Tree h) (x : Fin (width h)) :
    neighborVisits d p x + 1 ≤ (h+2)*2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases p with ⟨s,cs⟩
    have cb := ih (cs (hi x)) (lo x)
    have sb := ih s (hi x)
    have ash := allBranches_closed h
    rw [Nat.pow_succ] at ash
    have he : (h+1+2)*2^(h+1) = ((h+2)*2^h)*2 + (2^h)*2 := by
      rw [show h+1+2 = h+2+1 by omega,Nat.pow_succ,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    rw [he]
    cases e : neighbor d (cs (hi x)) (lo x) with
    | some k => simp [neighborVisits,e]; omega
    | none =>
      cases f : neighbor d s (hi x) with
      | none => simp [neighborVisits,e,f]; omega
      | some i =>
        have eb := extremeVisits_bound d (cs i)
        simp [neighborVisits,e,f]
        change 1 + neighborVisits d (cs (hi x)) (lo x) +
          (neighborVisits d s (hi x) + extremeVisits d (cs i)) + 1 ≤ _
        omega

def scanBudget : ℕ → ℕ
  | 0 => 3
  | h+1 => 1+width h*scanBudget h

theorem two_le_width (h : ℕ) : 2 ≤ width h := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 2 ≤ width h*width h
    exact (by omega : 2 ≤ 2*2).trans (Nat.mul_le_mul ih ih)

theorem scanBudget_bound (h : ℕ) : scanBudget h + 1 ≤ 2 * width h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have prod := Nat.mul_le_mul_left (width h) ih
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (width h) 2,Nat.mul_assoc] at prod
    simp only [scanBudget,width,Nat.mul_one] at prod ⊢
    have wh := two_le_width h
    omega

def eraseBudget : ℕ → ℕ
  | 0 => 1
  | h+1 => 1+2*eraseBudget h+scanBudget h

theorem eraseBudget_bound (h : ℕ) : eraseBudget (h+1) ≤ 6*width h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have sb := scanBudget_bound (h+1)
    change 1 + 2*eraseBudget (h+1) + scanBudget (h+1) ≤ 6*width (h+1)
    cases h with
    | zero => decide
    | succ h =>
      have wh := two_le_width h
      have four : 4 ≤ width (h+1) := Nat.mul_le_mul wh wh
      have mul := Nat.mul_le_mul_right (width (h+1)) four
      change 4*width (h+1) ≤ width (h+2) at mul
      change 1 + 2*eraseBudget (h+2) + scanBudget (h+2) ≤ 6*width (h+2)
      change eraseBudget (h+2) ≤ 6*width (h+1) at ih
      change scanBudget (h+2) + 1 ≤ 2*width (h+2) at sb
      omega

end CLRS.VEB.Proto
