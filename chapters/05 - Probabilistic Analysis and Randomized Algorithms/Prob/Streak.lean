import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! # §5.4.3. The longest streak of heads

A path is a list of independent fair bits, with true denoting heads.
The average branches into two equally weighted continuations at each flip.
All indices are zero-based. The count of starts includes overlapping runs. -/

namespace CLRS.Prob.Streak
open Real Filter Asymptotics Finset
noncomputable section

def front : List Bool → ℕ
  | [] => 0
  | true :: t => front t + 1
  | false :: _ => 0

def longest : List Bool → ℕ
  | [] => 0
  | b :: t => max (front (b :: t)) (longest t)

theorem front_le (xs : List Bool) : front xs ≤ longest xs := by
  cases xs with
  | nil => exact le_rfl
  | cons _ _ => exact le_max_left _ _

theorem longest_le (xs : List Bool) : longest xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    have h := (front_le xs).trans ih
    cases b <;> simp only [longest, front, List.length_cons] <;> omega

abbrev Obs := List Bool → ℝ

def avg : ℕ → Obs → ℝ
  | 0, f => f []
  | n+1, f => (avg n (fun t => f (true :: t)) + avg n (fun t => f (false :: t))) / 2

theorem avg_mono {f g : Obs} {n : ℕ} (h : ∀ t, t.length = n → f t ≤ g t) :
    avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg, avg]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih fun t ht => h _ (by simp [ht])) (ih fun t ht => h _ (by simp [ht]))) zero_le_two

theorem avg_congr {f g : Obs} {n : ℕ} (h : ∀ t, t.length = n → f t = g t) :
    avg n f = avg n g :=
  le_antisymm (avg_mono fun t ht => (h t ht).le) (avg_mono fun t ht => (h t ht).ge)

@[simp] theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,ih]; ring

theorem avg_add (n : ℕ) (f g : Obs) :
    avg n (fun t => f t + g t) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg, avg, ih (fun t => f (true :: t)) (fun t => g (true :: t)),
      ih (fun t => f (false :: t)) (fun t => g (false :: t))]
    ring

theorem avg_mul (n : ℕ) (a : ℝ) (f : Obs) :
    avg n (fun t => a * f t) = a * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg, ih (fun t => f (true :: t)), ih (fun t => f (false :: t))]
    ring

theorem avg_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Obs) :
    avg n (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avg n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    simp_rw [sum_insert h]
    rw [avg_add, ih]

def atPos (i k : ℕ) (t : List Bool) : ℝ := if k ≤ front (t.drop i) then 1 else 0
def starts (n k : ℕ) (t : List Bool) : ℝ := ∑ i ∈ range (n+1-k), atPos i k t
def hit (k : ℕ) (t : List Bool) : ℝ := if k ≤ longest t then 1 else 0
def miss (k : ℕ) (t : List Bool) : ℝ := if longest t < k then 1 else 0
def tail (n k : ℕ) := avg n (hit k)
def failure (n k : ℕ) := avg n (miss k)
def expected (n : ℕ) := avg n (fun t => (longest t : ℝ))

theorem complementary (n k : ℕ) : tail n k + failure n k = 1 := by
  unfold tail failure
  rw [← avg_add]
  refine Eq.trans (avg_congr (g := fun _ => 1) ?_) (avg_const _ _)
  intro t _
  unfold hit miss
  split_ifs <;> first | rfl | norm_num
  all_goals omega

theorem failure_bounds (n k : ℕ) : 0 ≤ failure n k ∧ failure n k ≤ 1 := by
  unfold failure
  constructor
  · exact (avg_const _ 0).symm.le.trans (avg_mono fun _ _ => by unfold miss; split <;> norm_num)
  · exact (avg_mono (g:=fun _ => 1) fun _ _ => by unfold miss; split <;> norm_num).trans
      (avg_const _ _).le

/-- Equation (5.8), first at the beginning of a path. -/
theorem first_prob (k m : ℕ) : avg (m+k) (atPos 0 k) = 1 / 2^k := by
  induction k with
  | zero => unfold atPos; simp
  | succ k ih =>
    rw [← Nat.add_assoc, avg]
    have ht : (fun t => atPos 0 (k+1) (true::t)) = atPos 0 k := by
      funext t
      simp [atPos, front]
    have hf : (fun t => atPos 0 (k+1) (false::t)) = (fun _ => (0:ℝ)) := by
      funext t
      simp [atPos, front]
    rw [ht, hf, ih, avg_const, pow_succ]
    ring

theorem atPos_prob {n i k : ℕ} (h : i+k ≤ n) : avg n (atPos i k) = 1 / 2^k := by
  induction i generalizing n with
  | zero => simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using first_prob k (n-k)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e (b : Bool) : (fun t => atPos (i+1) k (b::t)) = atPos i k := by
        funext t
        simp [atPos]
      rw [avg,e,e,ih (by omega)]
      ring

/-- Expected number of length-k windows, including overlapping ones. -/
theorem expected_starts (n k : ℕ) :
    avg n (starts n k) = (↑(n+1-k) : ℝ) / 2^k := by
  unfold starts
  rw [avg_sum n _ (fun i => atPos i k)]
  calc
    _ = ∑ _ ∈ range (n+1-k), (1:ℝ) / 2^k := by
      refine sum_congr rfl fun i hi => atPos_prob ?_
      rw [mem_range] at hi
      omega
    _ = _ := by simp [div_eq_mul_inv]

theorem witness {k : ℕ} {t : List Bool} (h : k ≤ longest t) :
    ∃ i : ℕ, i + k ≤ t.length ∧ k ≤ front (t.drop i) := by
  induction t with
  | nil => exact ⟨0, by simpa [longest] using h, by simpa [longest, front] using h⟩
  | cons b t ih =>
    rw [longest, le_max_iff] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h.trans ((front_le _).trans (longest_le _)), by simpa⟩
    obtain ⟨i,hi,hk⟩ := ih h
    exact ⟨i+1,by simp only [List.length_cons]; omega, by simpa using hk⟩

theorem union_bound (n k : ℕ) : tail n k ≤ (↑(n+1-k) : ℝ) / 2^k := by
  rw [← expected_starts]
  refine avg_mono fun t ht => ?_
  have h (i : ℕ) (_ : i ∈ range (n+1-k)) : 0 ≤ atPos i k t := by
    unfold atPos
    split <;> norm_num
  unfold hit starts
  split
  · rename_i hle
    obtain ⟨i,hi,hk⟩ := witness hle
    have e : atPos i k t = 1 := if_pos hk
    exact e.ge.trans (single_le_sum h (mem_range.mpr (by omega)))
  · exact sum_nonneg h

/-- Equation (5.10). -/
theorem expected_distribution (n : ℕ) :
    expected n = ∑ j ∈ range (n+1), (j:ℝ) * avg n (fun t => if longest t = j then 1 else 0) := by
  unfold expected
  simp_rw [← avg_mul]
  rw [← avg_sum n _ (fun (j : ℕ) t => (j:ℝ) * if longest t = j then 1 else 0)]
  refine avg_congr fun t ht => ?_
  have hm : longest t ∈ range (n+1) := mem_range.mpr (by have := longest_le t; omega)
  simp [mul_ite, hm]

end
end CLRS.Prob.Streak
