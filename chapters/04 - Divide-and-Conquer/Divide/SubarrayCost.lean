import Divide.Subarray
import Divide.Trees

/-!
# Maximum-subarray costs

Count input reads in the unit-cost array model. Each scan iteration,
singleton leaf and forward step reads one element. All other work per
step or recursion node is bounded by a constant. The instrumented functions
below retain the ordinary result as well as the read count.
-/

open Filter Real Asymptotics
namespace CLRS.Divide.Subarray
variable {R : Type*} [CommRing R] [LinearOrder R]

def scanMeter (f : ℕ → R) : ℕ → Scan R × ℕ
  | 0 => let v := f 0; (⟨0,v,v⟩,1)
  | k+1 =>
    let (s,c) := scanMeter f k
    let v := s.total + f (k+1)
    (if s.best < v then ⟨k+1,v,v⟩ else ⟨s.idx,s.best,v⟩, c+1)

theorem scan_meter (f : ℕ → R) (k : ℕ) : scanMeter f k = (scan f k, k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scanMeter, ih, scan]

def crossingMeter (A : ℕ → R) (l m h : ℕ) : Segment R × ℕ :=
  let (x,u) := scanMeter (fun i => A (m-1-i)) (m-l-1)
  let (y,v) := scanMeter (fun i => A (m+i)) (h-m-1)
  (⟨m-1-x.idx, m+y.idx+1, x.best+y.best⟩, u+v)

theorem crossing_reads (A : ℕ → R) {l m h : ℕ} (hl : l < m) (hr : m < h) :
    crossingMeter A l m h = (crossing A l m h, h-l) := by
  unfold crossingMeter
  rw [scan_meter, scan_meter]
  dsimp only
  rw [show (m-l-1+1)+(h-m-1+1) = h-l by omega]
  rfl

def bruteMeter (A : ℕ → R) (l h : ℕ) : Segment R × ℕ :=
  if h ≤ l+1 then (unitSegment A l, 1)
  else
    let (s,u) := scanMeter (fun i => A (l+i)) (h-l-1)
    let (y,v) := bruteMeter A (l+1) h
    (better ⟨l,l+s.idx+1,s.best⟩ y, u+v)
termination_by h-l
decreasing_by omega

def bruteCount : ℕ → ℕ
  | 0 => 0
  | n+1 => n+1 + bruteCount n

theorem brute_reads (A : ℕ → R) {l h : ℕ} (hl : l < h) :
    bruteMeter A l h = (brute A l h, bruteCount (h-l)) := by
  induction hn : h-l using Nat.strong_induction_on generalizing l h with
  | h n ih =>
    rw [bruteMeter,brute]
    split_ifs with hsmall
    · rw [show n = 1 by omega]; rfl
    · rw [scan_meter, ih _ (show h-(l+1) < n by omega) (by omega) rfl]
      have hc : bruteCount n = h-l-1+1 + bruteCount (h-(l+1)) := by
        rw [show n = h-(l+1)+1 by omega, bruteCount, show h-l-1 = h-(l+1) by omega]
      rw [hc]
      rfl

theorem double_brute (n : ℕ) : 2 * bruteCount n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bruteCount, mul_add, ih]; ring

/-- One step per nonempty interval, equivalently one per pair of trade dates. -/
theorem brute_pairs (n : ℕ) : bruteCount n = (n+1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm, ← double_brute,
    Nat.mul_div_cancel_left _ (by decide)]

theorem brute_quadratic :
    (fun n : ℕ => (bruteCount n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)^2) := by
  have eq (n : ℕ) : 2 * (bruteCount n : ℝ) = (n : ℝ) * (n+1) := by
    exact_mod_cast double_brute n
  constructor
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [eq n, show (1 : ℝ) ≤ n by exact_mod_cast hn]
  · apply IsBigO.of_bound 2
    filter_upwards with n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [eq n, Nat.cast_nonneg (α := ℝ) n]

def solveMeter (cutoff : ℕ) (A : ℕ → R) (l h : ℕ) : Segment R × ℕ :=
  if h ≤ l+1 then (unitSegment A l,1)
  else if h-l < cutoff then bruteMeter A l h
  else
    let m := mid l h
    let (x,a) := solveMeter cutoff A l m
    let (y,b) := solveMeter cutoff A m h
    let (z,c) := crossingMeter A l m h
    (better (better x y) z, a+b+c)
termination_by h-l
decreasing_by all_goals unfold mid; omega

/-- Equations (4.5)–(4.7) including both integer roundings and a hybrid cutoff. -/
def solveCount (cutoff n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else if n < cutoff then bruteCount n
  else solveCount cutoff ((n+1)/2) + solveCount cutoff (n/2) + n
termination_by n
decreasing_by all_goals omega

theorem solve_reads (cutoff : ℕ) (A : ℕ → R) {l h : ℕ} (hl : l < h) :
    solveMeter cutoff A l h = (solve cutoff A l h, solveCount cutoff (h-l)) := by
  induction hn : h-l using Nat.strong_induction_on generalizing l h with
  | h n ih =>
    rw [solveMeter,solve,solveCount,hn]
    simp only [show n ≤ 1 ↔ h ≤ l+1 by omega]
    split_ifs with hs hc
    · rfl
    · rw [brute_reads A hl, hn]
    · have ⟨hlm,hmh⟩ := interior (not_le.mp hs)
      rw [ih _ (show mid l h-l < n by omega) hlm rfl, ih _ (show h-mid l h < n by omega) hmh rfl,
        crossing_reads A hlm hmh, hn, show mid l h-l = (n+1)/2 by unfold mid; omega,
        show h-mid l h = n/2 by unfold mid; omega]

theorem solveCount_step {n : ℕ} (hn : 2 ≤ n) :
    solveCount 0 n = solveCount 0 (n/2) + solveCount 0 ((n+1)/2) + n := by
  rw [solveCount, if_neg (by omega), if_neg (by omega), add_comm (solveCount _ _)]

theorem divide_exact (k : ℕ) : solveCount 0 (2^k) = (k+1) * 2^k := by
  induction k with
  | zero => rw [pow_zero, solveCount]; rfl
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    rw [pow_succ, solveCount_step (by omega), show 2^k*2/2 = 2^k by omega,
      show (2^k*2+1)/2 = 2^k by omega, ih]
    ring

theorem divide_nlogn :
    (fun n : ℕ => (solveCount 0 n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) * logb 2 n) := by
  apply Trees.merge_split (fun n : ℕ => (solveCount 0 n : ℝ)) (c := 1) (C := 1) one_pos one_pos (Nat.cast_nonneg _)
  intro n hn
  rw [solveCount_step hn]
  simp

theorem divide_beats_brute :
    (fun n : ℕ => (solveCount 0 n : ℝ)) =o[atTop] (fun n : ℕ => (bruteCount n : ℝ)) := by
  have lg : logb 2 =o[atTop] (id : ℝ → ℝ) := by
    change (fun x : ℝ => log x / log 2) =o[atTop] (id : ℝ → ℝ)
    simpa only [div_eq_inv_mul] using
      (Real.isLittleO_log_id_atTop.const_mul_left (log 2)⁻¹)
  refine divide_nlogn.trans_isLittleO (IsLittleO.trans_isTheta ?_ brute_quadratic.symm)
  simpa only [sq, Function.comp_apply, id_eq] using
    (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO
      (lg.comp_tendsto tendsto_natCast_atTop_atTop)

/-- Meter the singleton initialization and each forward extension. -/
def forwardMeter (A : ℕ → R) (l k : ℕ) : (Segment R × Segment R) × ℕ :=
  let x := unitSegment A l
  Nat.fold k (fun i _ s => (update A (l+i+1) s.1, s.2+1)) ((x,x),1)

theorem forward_meter (A : ℕ → R) (l k : ℕ) :
    forwardMeter A l k = (forward A l k, k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold forwardMeter forward at *
    dsimp only at *
    rw [Nat.fold_succ, Nat.fold_succ (α := Segment R × Segment R), ih]

theorem linear_reads (A : ℕ → R) {l h : ℕ} (hl : l < h) :
    ((forwardMeter A l (h-l-1)).1.2, (forwardMeter A l (h-l-1)).2) =
      (linear A l h, h-l) := by
  rw [forward_meter]
  dsimp only [linear]
  rw [show h-l-1+1 = h-l by omega]

end CLRS.Divide.Subarray
