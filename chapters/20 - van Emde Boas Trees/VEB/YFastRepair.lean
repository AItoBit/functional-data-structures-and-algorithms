import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic

namespace CLRS.VEB.YFast

/-- At scale `w > 0`, ordinary buckets hold between `2*w` and `8*w`
keys. Sizes between `4*w` and `6*w` carry no stored credit. -/
def bucketCredit (w n : ℕ) : ℕ := max (4*w-n) (n-6*w)

theorem bucketCredit_lipschitz (w n m : ℕ) (h₁ : n ≤ m+1) (h₂ : m ≤ n+1) :
    bucketCredit w m ≤ bucketCredit w n+1 := by
  unfold bucketCredit
  omega

/-- A repair may split one large bucket, or combine a nearly empty bucket
with an adjacent one and split the combination only when necessary. -/
def splitKeys (xs : List ℕ) : List (List ℕ) :=
  [xs.take (xs.length/2), xs.drop (xs.length/2)]

def repairOverflow (xs : List ℕ) := splitKeys xs

def repairUnderflow (w : ℕ) (xs ys : List ℕ) : List (List ℕ) :=
  let keys := xs ++ ys
  if keys.length ≤ 7*w then [keys] else splitKeys keys

theorem split_flatten (xs : List ℕ) : (splitKeys xs).flatten = xs := by
  simp [splitKeys,List.take_append_drop]

theorem underflow_flatten (w : ℕ) (xs ys : List ℕ) :
    (repairUnderflow w xs ys).flatten = xs ++ ys := by
  unfold repairUnderflow
  dsimp only
  split
  · simp
  · exact split_flatten _

def credit (w : ℕ) (bs : List (List ℕ)) : ℕ :=
  (bs.map (fun xs => bucketCredit w xs.length)).sum

def ordinary (w : ℕ) (bs : List (List ℕ)) : Prop :=
  ∀ xs ∈ bs, 2*w ≤ xs.length ∧ xs.length ≤ 8*w

theorem overflow_paid (w : ℕ) (xs : List ℕ) (_pos : 0 < w)
    (len : xs.length = 8*w+1) :
    ordinary w (repairOverflow xs) ∧ credit w (repairOverflow xs) + w ≤ bucketCredit w xs.length := by
  have h₁ : (xs.take (xs.length/2)).length = 4*w := by simp [len]; omega
  have h₂ : (xs.drop (xs.length/2)).length = 4*w+1 := by simp [len]; omega
  constructor
  · intro l hl
    simp [repairOverflow,splitKeys] at hl
    rcases hl with rfl | rfl <;> omega
  · simp [repairOverflow,splitKeys,credit,h₁,h₂,bucketCredit]
    omega

theorem underflow_paid (w : ℕ) (xs ys : List ℕ) (_pos : 0 < w)
    (low : xs.length + 1 = 2*w) (hl : 2*w ≤ ys.length) (hh : ys.length ≤ 8*w) :
    ordinary w (repairUnderflow w xs ys) ∧
      credit w (repairUnderflow w xs ys) + w ≤ bucketCredit w xs.length + bucketCredit w ys.length := by
  unfold repairUnderflow
  dsimp only
  split
  · rename_i h
    have e : (xs ++ ys).length = xs.length + ys.length := List.length_append
    constructor
    · intro l hm
      simp only [List.mem_singleton] at hm
      subst l
      omega
    · simp [credit,bucketCredit]
      omega
  · rename_i h
    have e : (xs ++ ys).length = xs.length + ys.length := List.length_append
    have a : ((xs ++ ys).take ((xs ++ ys).length/2)).length = (xs.length+ys.length)/2 := by
      rw [List.length_take,e,Nat.min_eq_left (by omega)]
    have b : ((xs ++ ys).drop ((xs ++ ys).length/2)).length =
        xs.length+ys.length-(xs.length+ys.length)/2 := by simp
    constructor
    · intro l hm
      simp only [splitKeys,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl
      · rw [a]; omega
      · rw [b]; omega
    · simp [splitKeys,credit,a,b,bucketCredit]
      omega

/-- Composition of local cost/credit inequalities. The repair charge is
linear in the scale, allowing a constant number of representative
updates with an x-fast index. -/
theorem amortized_run (w : ℕ) (changes : List ℕ) (before after : ℕ)
    (ledger : before + changes.length ≥ after + w*changes.sum) :
    w*changes.sum ≤ before + changes.length :=
  (Nat.le_add_left _ _).trans ledger

theorem total_slot_space (w : ℕ) (bs : List (List ℕ)) (valid : ordinary w bs) :
    bs.length*w ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons xs bs ih =>
    have h := (valid xs (by simp)).1
    have l := ih (fun ys hy => valid ys (List.mem_cons_of_mem _ hy))
    simp [List.length_flatten,Nat.succ_mul] at *
    omega


@[simp] theorem credit_append (w : ℕ) (as bs : List (List ℕ)) :
    credit w (as++bs) = credit w as + credit w bs := by
  simp [credit]

inductive BucketEdit (w : ℕ) : List (List ℕ) → List (List ℕ) → ℕ → ℕ → Prop where
  | one (pre post : List (List ℕ)) (xs ys : List ℕ)
      (lo : xs.length ≤ ys.length+1) (hi : ys.length ≤ xs.length+1) :
      BucketEdit w (pre ++ [xs] ++ post) (pre ++ [ys] ++ post) 1 0
  | overflow (pre post : List (List ℕ)) (xs : List ℕ)
      (pos : 0 < w) (len : xs.length = 8*w+1) :
      BucketEdit w (pre ++ [xs] ++ post) (pre ++ repairOverflow xs ++ post) 0 w
  | underflow (pre post : List (List ℕ)) (xs ys : List ℕ)
      (pos : 0 < w) (low : xs.length+1 = 2*w)
      (lo : 2*w ≤ ys.length) (hi : ys.length ≤ 8*w) :
      BucketEdit w (pre ++ [xs,ys] ++ post) (pre ++ repairUnderflow w xs ys ++ post) 0 w

theorem edit_charge (w : ℕ) {as bs : List (List ℕ)} {updates work : ℕ}
    (h : BucketEdit w as bs updates work) :
    work + credit w bs ≤ credit w as + updates := by
  cases h with
  | one pre post xs ys lo hi =>
    have p := bucketCredit_lipschitz w xs.length ys.length lo hi
    simp [credit] at *
    omega
  | overflow pre post xs pos len =>
    have p := (overflow_paid w xs pos len).2
    simp only [credit_append]
    change w + (credit w pre + credit w (repairOverflow xs) + credit w post) ≤
      credit w pre + (bucketCredit w xs.length + 0) + credit w post + 0
    omega
  | underflow pre post xs ys pos low lo hi =>
    have p := (underflow_paid w xs ys pos low lo hi).2
    simp only [credit_append]
    change w + (credit w pre + credit w (repairUnderflow w xs ys) + credit w post) ≤
      credit w pre + (bucketCredit w xs.length + (bucketCredit w ys.length + 0)) +
      credit w post + 0
    omega

inductive RepairSequence (w : ℕ) : List (List ℕ) → List (List ℕ) → ℕ → ℕ → Prop where
  | nil : RepairSequence w bs bs 0 0
  | cons : BucketEdit w as bs updates work →
      RepairSequence w bs cs extra remaining →
      RepairSequence w as cs (updates+extra) (work+remaining)

theorem repair_amortized (w : ℕ) {as bs : List (List ℕ)} {updates work : ℕ}
    (run : RepairSequence w as bs updates work) :
    work + credit w bs ≤ credit w as + updates := by
  induction run with
  | nil => simp
  | cons step _ ih => have q := edit_charge w step; omega

end CLRS.VEB.YFast
