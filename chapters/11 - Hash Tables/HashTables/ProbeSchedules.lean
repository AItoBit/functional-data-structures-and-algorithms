import HashTables.OpenAddress
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

namespace CLRS.HashTables.OpenAddress

/-- Probe number `i` in a double-hashing schedule. Linear probing is the
special case `step = 1`. -/
def doubleProbe (m offset step i : ℕ) : ℕ := (offset + i * step) % m

/-- The order of the step gives the number of distinct positions in the
probe cycle. A zero step has period one. -/
theorem doubleProbe_eq_iff {m : ℕ} (hm : 0 < m) (offset step : ℕ) {i j : ℕ} (hij : i ≤ j) :
    doubleProbe m offset step i = doubleProbe m offset step j ↔ m / m.gcd step ∣ j - i := by
  let d := m.gcd step
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have hmd : d ∣ m := Nat.gcd_dvd_left _ _
  have hsd : d ∣ step := Nat.gcd_dvd_right _ _
  have hc : (m / d).Coprime (step / d) := Nat.coprime_div_gcd_div_gcd hd
  calc
    _ ↔ i * step ≡ j * step [MOD m] :=
      ⟨Nat.ModEq.add_left_cancel' offset, fun h => (Nat.ModEq.refl offset).add h⟩
    _ ↔ m ∣ (j - i) * step := by
      rw [Nat.sub_mul, Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hij)]
    _ ↔ m / d ∣ (j - i) * (step / d) := by
      have he : d * ((j - i) * (step / d)) = (j - i) * step := by
        rw [mul_left_comm, Nat.mul_div_cancel' hsd]
      constructor
      · intro h
        rw [← Nat.mul_div_cancel' hmd, ← he] at h
        exact Nat.dvd_of_mul_dvd_mul_left hd h
      · intro h
        have h' := Nat.mul_dvd_mul_left d h
        simpa [he, Nat.mul_div_cancel' hmd] using h'
    _ ↔ _ := hc.dvd_mul_right

theorem doubleProbe_period {m : ℕ} (hm : 0 < m) (offset step i : ℕ) :
    doubleProbe m offset step (i + m / m.gcd step) = doubleProbe m offset step i := by
  symm
  apply (doubleProbe_eq_iff hm offset step (Nat.le_add_right ..)).mpr
  rw [Nat.add_sub_cancel_left]

theorem doubleProbe_injective_cycle {m : ℕ} (hm : 0 < m) (offset step : ℕ) :
    Function.Injective (fun i : Fin (m / m.gcd step) => doubleProbe m offset step i) := by
  intro i j h
  apply Fin.ext
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
  · have hd := (doubleProbe_eq_iff hm offset step hlt.le).mp h
    have := Nat.le_of_dvd (by omega : 0 < (j : ℕ) - i) hd
    have := j.isLt
    omega
  · have hd := (doubleProbe_eq_iff hm offset step hlt.le).mp h.symm
    have := Nat.le_of_dvd (by omega : 0 < (i : ℕ) - j) hd
    have := i.isLt
    omega

theorem doubleProbe_first_return {m : ℕ} (hm : 0 < m) (offset step : ℕ) :
    IsLeast {i | 0 < i ∧ doubleProbe m offset step i = doubleProbe m offset step 0}
      (m / m.gcd step) := by
  refine ⟨⟨Nat.div_gcd_pos_of_pos_left _ hm, ?_⟩, ?_⟩
  · simpa only [zero_add] using doubleProbe_period hm offset step 0
  · rintro i ⟨hi, h⟩
    have hd := (doubleProbe_eq_iff hm offset step (Nat.zero_le i)).mp h.symm
    exact Nat.le_of_dvd hi (by simpa using hd)

def doubleSchedule {m : ℕ} (hm : 0 < m) (offset step : α → ℕ) : Schedule m α :=
  fun k => List.ofFn fun i : Fin m => ⟨doubleProbe m (offset k) (step k) i, Nat.mod_lt _ hm⟩

theorem doubleSchedule_complete {m : ℕ} (hm : 0 < m) (offset step : α → ℕ)
    (k : α) (hc : m.Coprime (step k)) : ∀ j, j ∈ doubleSchedule hm offset step k := by
  have hdiv : m / m.gcd (step k) = m := by rw [show m.gcd (step k) = 1 from hc, Nat.div_one]
  let f : Fin m → Fin m := fun i =>
    ⟨doubleProbe m (offset k) (step k) i, Nat.mod_lt _ hm⟩
  have hfun : Function.Injective f := by
    have h := doubleProbe_injective_cycle hm (offset k) (step k)
    rw [hdiv] at h
    exact fun _ _ he => h (congrArg Fin.val he)
  intro j
  exact List.mem_ofFn.mpr (Finite.surjective_of_injective hfun j)

/-- Offsets of the incremental quadratic scheme in Problem 11-3. -/
def triangular (i : ℕ) : ℕ := i * (i + 1) / 2

theorem twice_triangular (i : ℕ) : 2 * triangular i = i * (i + 1) := by
  apply Nat.mul_div_cancel'
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self i)

theorem triangular_succ (i : ℕ) : triangular (i + 1) = triangular i + (i + 1) := by
  have he : 2 * (triangular i + (i + 1)) = (i + 1) * (i + 1 + 1) := by
    rw [mul_add, twice_triangular]
    ring
  rw [← twice_triangular] at he
  omega

/-- The constants in the quadratic form are both one half. -/
theorem triangular_coefficients (i : ℕ) :
    (triangular i : ℚ) = (1/2 : ℚ) * i + (1/2 : ℚ) * (i : ℚ)^2 := by
  have ht : (2 : ℚ) * triangular i = (i : ℚ) * ((i : ℚ) + 1) := by
    exact_mod_cast twice_triangular i
  calc
    _ = (2 * (triangular i : ℚ)) / 2 := by ring
    _ = _ := by rw [ht]; ring

/-- Adding `i+1` before wrapping agrees with the quadratic formula. -/
theorem quadratic_step {m : ℕ} (offset i : ℕ) :
    ((offset + triangular i) % m + (i + 1)) % m =
      (offset + triangular (i + 1)) % m := by
  rw [Nat.mod_add_mod, triangular_succ, Nat.add_assoc]

theorem triangular_injective_mod_power (r : ℕ) (offset : ℕ) :
    Function.Injective (fun i : Fin (2 ^ r) => (offset + triangular i) % 2 ^ r) := by
  intro i j eq
  apply Fin.ext
  by_contra hn
  wlog hlt : (i : ℕ) < j generalizing i j
  · exact this (i := j) (j := i) eq.symm (Ne.symm hn) (by omega)
  have he : triangular i ≡ triangular j [MOD 2 ^ r] :=
    Nat.ModEq.add_left_cancel' offset eq
  have he2 := he.mul_left' 2
  rw [twice_triangular, twice_triangular] at he2
  have hprod : (i : ℕ) * ((i : ℕ) + 1) ≤ j * (j + 1) :=
    Nat.mul_le_mul hlt.le (by omega)
  have hd := (Nat.modEq_iff_dvd' hprod).mp he2
  have factor : (j : ℕ) * (j + 1) - (i : ℕ) * (i + 1) =
      (j - (i : ℕ)) * (j + i + 1) := by
    have haj : (j : ℕ) = i + (j - (i : ℕ)) := by omega
    have heq : (j : ℕ) * (j + 1) =
        (i : ℕ) * (i + 1) + (j - (i : ℕ)) * (j + i + 1) := by
      generalize h : (j : ℕ) - i = d at *
      rw [haj]
      ring
    rw [heq]
    omega
  have hi := i.isLt
  have hj := j.isLt
  have h1 : 0 < (j : ℕ) - i := by omega
  have h2 : (j : ℕ) - i < 2 * 2 ^ r := by omega
  have h3 : 0 < (j : ℕ) + i + 1 := by omega
  have h4 : (j : ℕ) + i + 1 < 2 * 2 ^ r := by omega
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  rw [factor, ← hpow] at hd
  by_cases odd : Odd ((j : ℕ) - i)
  · have hc := (Nat.coprime_two_left.mpr odd).pow_left (r + 1)
    have h := Nat.le_of_dvd h3 (hc.dvd_mul_left.mp hd)
    omega
  · have os : Odd ((j : ℕ) + i + 1) := by
      rw [Nat.odd_iff] at odd ⊢
      omega
    have hc := (Nat.coprime_two_left.mpr os).pow_left (r + 1)
    have h := Nat.le_of_dvd h1 (hc.dvd_mul_right.mp hd)
    omega

def quadraticPowerSchedule (r : ℕ) (offset : α → ℕ) : Schedule (2 ^ r) α :=
  fun k => List.ofFn fun i : Fin (2 ^ r) =>
    ⟨(offset k + triangular i) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem quadraticPowerSchedule_complete (r : ℕ) (offset : α → ℕ) (k : α) :
    ∀ j, j ∈ quadraticPowerSchedule r offset k := by
  intro j
  apply List.mem_ofFn.mpr
  apply Finite.surjective_of_injective (f := fun i : Fin (2 ^ r) =>
    (⟨(offset k + triangular i) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ r))) _ j
  intro i t h
  exact triangular_injective_mod_power r _ (congrArg Fin.val h)

theorem quadraticPowerSchedule_nodup (r : ℕ) (offset : α → ℕ) (k : α) :
    (quadraticPowerSchedule r offset k).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  exact triangular_injective_mod_power r _ (congrArg Fin.val h)

theorem quadratic_full_miss [DecidableEq α] (r : ℕ) (offset : α → ℕ) (k : α)
    (T : Table (2 ^ r) α) (full : ∀ i, T i ≠ .empty) (miss : ∀ i, T i ≠ .key k) :
    search (quadraticPowerSchedule r offset) T k = (none, 2 ^ r) := by
  simpa only [search, quadraticPowerSchedule, List.length_ofFn] using
    lookup_full_miss T k (quadraticPowerSchedule r offset k) (fun i _ => ⟨full i, miss i⟩)

def runInsertions (probes : Schedule m α) : List α → Table m α → Table m α × List (Option (Fin m) × ℕ)
  | [], T => (T, [])
  | k :: ks, T =>
    match insert probes T k with
    | (none, work) =>
      let (U, trace) := runInsertions probes ks T
      (U, (none, work) :: trace)
    | (some (i, S), work) =>
      let (U, trace) := runInsertions probes ks S
      (U, (some i, work) :: trace)

def sampleKeys : List ℕ := [10, 22, 31, 4, 15, 28, 17, 88, 59]
def sampleLinear : Schedule 11 ℕ := doubleSchedule (by decide) id (fun _ => 1)
def sampleDouble : Schedule 11 ℕ := doubleSchedule (by decide) id (fun k => 1 + k % 10)
def sampleQuadratic : Schedule 11 ℕ :=
  fun k => List.ofFn fun i : Fin 11 =>
    ⟨(k + (i : ℕ) + 3 * (i : ℕ)^2) % 11, Nat.mod_lt _ (by decide)⟩

def sampleSlots (h : Schedule 11 ℕ) : List (Slot ℕ) :=
  List.ofFn (runInsertions h sampleKeys empty).1

/-- The sample's quadratic parameters suffice for these keys, but they
do not give a permutation for an arbitrary insertion into its 11 slots. -/
theorem sampleQuadratic_repeat : ¬ (sampleQuadratic 0).Nodup := by decide

open Slot in
theorem sample_tables :
    sampleSlots sampleLinear = [key 22, key 88, Slot.empty, Slot.empty, key 4, key 15, key 28,
      key 17, key 59, key 31, key 10] ∧
    sampleSlots sampleQuadratic = [key 22, Slot.empty, key 88, key 17, key 4, Slot.empty, key 28,
      key 59, key 15, key 31, key 10] ∧
    sampleSlots sampleDouble = [key 22, Slot.empty, key 59, key 17, key 4, key 15, key 28,
      key 88, Slot.empty, key 31, key 10] := by decide

end CLRS.HashTables.OpenAddress
