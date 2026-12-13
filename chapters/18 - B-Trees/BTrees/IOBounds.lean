import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Binary search and comparison counts for §18.2-6. -/
namespace CLRS.BTrees.IOBounds

/-- Search a half-open interval of an array. The cost counts midpoint probes. -/
def binary (a : Array ℕ) (key start len : ℕ) : Bool × ℕ :=
  if empty : len = 0 then (false,0)
  else
    let mid := start + len/2
    let x := a[mid]?.getD 0
    if key = x then (true,1)
    else if key < x then
      let r := binary a key start (len/2)
      (r.1, r.2+1)
    else
      let r := binary a key (mid+1) (len-(len/2+1))
      (r.1, r.2+1)
termination_by len
decreasing_by all_goals omega

def probeBound (len : ℕ) := if len = 0 then 0 else Nat.log 2 len+1

theorem probeBound_mono {l r : ℕ} (h : l ≤ r) : probeBound l ≤ probeBound r := by
  by_cases le : l = 0
  · simp [probeBound, le]
  · have re : r ≠ 0 := by omega
    simpa [probeBound, le, re] using Nat.log_mono_right (b := 2) h

theorem probeBound_half {len : ℕ} (h : 0 < len) :
    probeBound (len/2)+1 = probeBound len := by
  by_cases small : len < 2
  · have one : len = 1 := by omega
    simp [one,probeBound]
  · have not0 : len/2 ≠ 0 := by omega
    simp only [probeBound, if_neg (ne_of_gt h), if_neg not0]
    rw [Nat.log_of_one_lt_of_le (b:=2) (by decide) (Nat.le_of_not_gt small)]

theorem binary_cost (a : Array ℕ) (key start len : ℕ) :
    (binary a key start len).2 ≤ probeBound len := by
  by_cases h : len = 0
  · rw [binary, dif_pos h, probeBound, if_pos h]
  · rw [binary, dif_neg h]
    have eq := probeBound_half (Nat.pos_of_ne_zero h)
    dsimp only
    split
    · have hpos : 0 < probeBound len := by omega
      exact hpos
    · split
      · have tail := binary_cost a key start (len/2)
        change (binary a key start (len/2)).2+1 ≤ probeBound len
        omega
      · have tail := binary_cost a key (start+len/2+1) (len-(len/2+1))
        have bound := probeBound_mono (show len-(len/2+1) ≤ len/2 by omega)
        change (binary a key (start+len/2+1) (len-(len/2+1))).2+1 ≤ probeBound len
        omega
termination_by len
decreasing_by all_goals omega

def Sorted (a : Array ℕ) :=
  ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j]

theorem binary_correct (a : Array ℕ) (key start len : ℕ) (ord : Sorted a)
    (bounds : start+len ≤ a.size) :
    (binary a key start len).1 = true ↔
      ∃ (i : ℕ) (hi : i < a.size), start ≤ i ∧ i < start+len ∧ a[i] = key := by
  by_cases h : len = 0
  · rw [binary,dif_pos h]
    simp [h]
    omega
  · let mid := start + len/2
    have hm : mid < a.size := by dsimp [mid]; omega
    have hm0 : start ≤ mid := by dsimp [mid]; omega
    have hm1 : mid < start+len := by dsimp [mid]; omega
    have get : a[mid]?.getD 0 = a[mid] := by simp [Array.getElem?_eq_getElem hm]
    rw [binary, dif_neg h]
    change (if key = a[mid]?.getD 0 then (true,1)
      else if key < a[mid]?.getD 0 then
        ((binary a key start (len/2)).1, (binary a key start (len/2)).2+1)
      else ((binary a key (mid+1) (len-(len/2+1))).1,
        (binary a key (mid+1) (len-(len/2+1))).2+1)).1 = true ↔ _
    rw [get]
    by_cases eq : key = a[mid]
    · simp [eq]
      exact ⟨mid,hm0,hm1,hm,rfl⟩
    · by_cases lt : key < a[mid]
      · simp only [if_neg eq, if_pos lt]
        rw [binary_correct a key start (len/2) ord (by omega)]
        constructor
        · rintro ⟨i,hi,lo,up,found⟩
          exact ⟨i,hi,lo,by omega,found⟩
        · rintro ⟨i,hi,lo,up,found⟩
          refine ⟨i,hi,lo,?_,found⟩
          change i < mid
          by_cases hle : i < mid
          · exact hle
          · have cmp := ord mid i hm hi (by omega)
            omega
      · simp only [if_neg eq, if_neg lt]
        have eqSize : mid+1+(len-(len/2+1)) = start+len := by dsimp [mid]; omega
        rw [binary_correct a key (mid+1) (len-(len/2+1)) ord (by rwa [eqSize]), eqSize]
        constructor
        · rintro ⟨i,hi,lo,up,found⟩
          exact ⟨i,hi,by omega,up,found⟩
        · rintro ⟨i,hi,lo,up,found⟩
          refine ⟨i,hi,?_,up,found⟩
          by_cases hle : mid+1 ≤ i
          · exact hle
          · have cmp := ord i mid hi hm (by omega)
            omega
termination_by len
decreasing_by all_goals omega

/-- Probe budget along a root-to-leaf path, including the root. -/
def pathCost (sizes : List ℕ) := (sizes.map probeBound).sum

theorem path_bound {bound : ℕ} (sizes : List ℕ) (h : ∀ i ∈ sizes, i ≤ bound) :
    pathCost sizes ≤ sizes.length * probeBound bound := by
  induction sizes with
  | nil => simp [pathCost]
  | cons i is ih =>
    have h₁ := probeBound_mono (h i (by simp))
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    simp only [pathCost, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

/-- A B-tree of height `height` has at most `height+1` visited
nodes, at most `2*t-1` keys per node, and at least `t^height`
keys when its height is positive. These imply a bound independent
of the minimum degree, including a tree consisting solely of its root. -/
theorem degree_independent (t height total : ℕ) (sizes : List ℕ)
    (ht : 2 ≤ t) (depth : sizes.length ≤ height+1)
    (nodeSize : ∀ i ∈ sizes, i ≤ 2*t-1)
    (rootSize : ∀ i ∈ sizes, i ≤ total)
    (keyBound : height ≠ 0 → t^height ≤ total) :
    pathCost sizes ≤ 6*(Nat.log 2 total+1) := by
  by_cases h0 : height = 0
  · have work := path_bound sizes rootSize
    have one : sizes.length ≤ 1 := by omega
    have m := Nat.mul_le_mul_right (probeBound total) one
    simp [probeBound] at m
    by_cases z : total = 0 <;> simp [probeBound,z] at * <;> omega
  · have lg : 1 ≤ Nat.log 2 t := Nat.log_pos (by decide) ht
    have tl : t ≠ 0 := by omega
    have logMul : Nat.log 2 (2*t) = Nat.log 2 t+1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by decide) tl]
    have pb : probeBound (2*t-1) ≤ 3*Nat.log 2 t := by
      have h := probeBound_mono (show 2*t-1 ≤ 2*t by omega)
      have no : 2*t ≠ 0 := by omega
      have p : probeBound (2*t) = Nat.log 2 t+2 := by simp [probeBound,no,logMul]
      rw [p] at h
      omega
    have hprod : 2^(Nat.log 2 t * height) ≤ total := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ tl) _).trans (keyBound h0)
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hprod
    have d : sizes.length ≤ 2*height := by omega
    have work := path_bound sizes nodeSize
    calc
      pathCost sizes ≤ sizes.length * probeBound (2*t-1) := work
      _ ≤ (2*height)*(3*Nat.log 2 t) := Nat.mul_le_mul d pb
      _ = 6*(Nat.log 2 t * height) := by ac_rfl
      _ ≤ 6*(Nat.log 2 total+1) := Nat.mul_le_mul_left _ (by omega)

end CLRS.BTrees.IOBounds
