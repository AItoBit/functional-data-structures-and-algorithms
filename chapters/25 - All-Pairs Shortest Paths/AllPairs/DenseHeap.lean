import AllPairs.Dense
import Mathlib.Data.List.Basic

namespace CLRS.AllPairs.Dense

def heapParent (d i : ℕ) : ℕ := (i-1)/d

def heapDepth (d i : ℕ) : ℕ :=
  if _h : 1 < d ∧ 0 < i then heapDepth d (heapParent d i)+1 else 0
termination_by i
decreasing_by
  have b := Nat.div_le_self (i-1) d
  unfold heapParent
  omega

theorem heapDepth_zero (d : ℕ) : heapDepth d 0 = 0 := by rw [heapDepth]; simp

theorem heapDepth_step {d i : ℕ} (hd : 1 < d) (hi : 0 < i) :
    heapDepth d i = heapDepth d (heapParent d i)+1 := by
  rw [heapDepth]
  simp [hd,hi]

theorem heapDepth_log (d i : ℕ) (hd : 1 < d) :
    heapDepth d i ≤ Nat.log d i + 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · subst i; simp [heapDepth_zero]
    · have hp : 0 < i := Nat.pos_of_ne_zero zero
      rw [heapDepth_step hd hp]
      by_cases small : i < d
      · have q : heapParent d i = 0 := Nat.div_eq_of_lt (by omega)
        simp [q,heapDepth_zero]
      · have hlt : heapParent d i < i := by
          have b := Nat.div_le_self (i-1) d
          unfold heapParent
          omega
        have hle : heapParent d i ≤ i/d := Nat.div_le_div_right (Nat.sub_le _ _)
        have w := (ih _ hlt).trans (Nat.add_le_add_right (Nat.log_mono_right hle) 1)
        have e := Nat.log_of_one_lt_of_le hd (Nat.le_of_not_gt small)
        omega

theorem heapDepth_le_levels {d n i : ℕ} (hd : 1 < d) (hi : i < n) :
    heapDepth d i ≤ levels d n :=
  (heapDepth_log d i hd).trans
    (Nat.add_le_add_right ((Nat.log_mono_right hi.le).trans (Nat.log_le_clog _ _)) 1)

theorem heapDepth_le_clog {d n i : ℕ} (hd : 1 < d) (hi : i < n) :
    heapDepth d i ≤ Nat.clog d n := by
  by_cases z : i = 0
  · subst i; simp [heapDepth_zero]
  · have limit := hi.trans_le (Nat.le_pow_clog hd n)
    exact (heapDepth_log d i hd).trans
      (Nat.log_lt_of_lt_pow z limit)

/-- A rise moves to the parent after each successful comparison. Reversing
this trace gives a descent along a choice of one child per level. -/
inductive Rise (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop (i : ℕ) : Rise d i i 0
  | step {i j k : ℕ} : 0 < i → Rise d (heapParent d i) j k → Rise d i j (k+1)

theorem rise_exact {d i j k : ℕ} (hd : 1 < d) (r : Rise d i j k) :
    heapDepth d i = heapDepth d j+k := by
  induction r with
  | stop i => simp
  | step hi _ ih => rw [heapDepth_step hd hi,ih,Nat.add_assoc]

theorem rise_steps {d n i j k : ℕ} (hd : 1 < d) (hi : i < n) (r : Rise d i j k) :
    k ≤ levels d n := by
  have q := rise_exact hd r
  have b := heapDepth_le_levels hd hi
  omega

/-- Count a terminal comparison as well, including the case in which
the first parent is inspected but no swap is made. -/
theorem insertion_decrease_comparisons {d n i j k : ℕ} (hd : 1 < d) (hi : i < n)
    (r : Rise d i j k) : k+1 ≤ insertWork d n := by
  have cap := heapDepth_le_clog hd hi
  have exactDepth := rise_exact hd r
  change k+1 ≤ Nat.clog d n+1
  omega

theorem extract_comparisons {d n root leaf k : ℕ} (hd : 1 < d) (hi : leaf < n)
    (trace : Rise d leaf root k) : d*k ≤ extractWork d n :=
  Nat.mul_le_mul_left _ (rise_steps hd hi trace)

def childSlots (n d i : ℕ) : List (Fin n) :=
  (List.range d).filterMap fun c =>
    let j := d*i+1+c
    if h : j < n then some ⟨j,h⟩ else none

theorem childSlots_length (n d i : ℕ) : (childSlots n d i).length ≤ d := by
  unfold childSlots
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem child_parent {n d i : ℕ} {j : Fin n} (hd : 0 < d)
    (child : j ∈ childSlots n d i) : heapParent d j.val = i := by
  obtain ⟨c,cm,choose⟩ := List.mem_filterMap.mp child
  have hc : c < d := List.mem_range.mp cm
  have eq : j.val = d*i+1+c := by
    dsimp only at choose
    split at choose
    · rename_i h
      exact congrArg Fin.val (Option.some.inj choose).symm
    · contradiction
  unfold heapParent
  rw [eq,show d*i+1+c-1 = d*i+c by omega,Nat.mul_comm d i,Nat.add_comm,
    Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hc]
  simp

/-- Inspect every existing child at a descent level. -/
def chooseChild (key : Fin n → ℤ) : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none,0)
  | j::js =>
    match chooseChild key js with
    | (none,c) => (some j,c+1)
    | (some k,c) => (some (if key j ≤ key k then j else k),c+1)

theorem chooseChild_inspections (key : Fin n → ℤ) (xs : List (Fin n)) :
    (chooseChild key xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    cases h : chooseChild key js with
    | mk x c =>
      cases x <;> simp [chooseChild,h] at ih ⊢ <;> omega

theorem chooseChild_none (key : Fin n → ℤ) (xs : List (Fin n)) :
    (chooseChild key xs).1 = none ↔ xs = [] := by
  cases xs with
  | nil => simp [chooseChild]
  | cons j js =>
    cases h : chooseChild key js with
    | mk x c => cases x <;> simp [chooseChild,h]

theorem chooseChild_minimal (key : Fin n → ℤ) (xs : List (Fin n)) (v : Fin n)
    (hv : (chooseChild key xs).1 = some v) : v ∈ xs ∧ ∀ z ∈ xs, key v ≤ key z := by
  induction xs generalizing v with
  | nil => simp [chooseChild] at hv
  | cons j js ih =>
    cases h : chooseChild key js with
    | mk x c =>
      cases x with
      | none =>
        have e : js = [] := (chooseChild_none key js).1 (by rw [h])
        subst js
        simp [chooseChild] at hv
        subst v
        simp
      | some x =>
        have p := ih x (by rw [h])
        by_cases decideMin : key j ≤ key x
        · simp [chooseChild,h,decideMin] at hv
          subst v
          refine ⟨by simp,fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          · exact decideMin.trans (p.2 _ hz)
        · simp [chooseChild,h,decideMin] at hv
          subst v
          refine ⟨by simp [p.1],fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_of_not_ge decideMin
          · exact p.2 _ hz

theorem per_level_extract_work (key : Fin n → ℤ) (d i : ℕ) :
    (chooseChild key (childSlots n d i)).2 ≤ d := by
  rw [chooseChild_inspections]
  exact childSlots_length _ _ _

end CLRS.AllPairs.Dense
