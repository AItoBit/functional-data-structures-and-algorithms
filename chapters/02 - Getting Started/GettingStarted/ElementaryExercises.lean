import GettingStarted.Insertion

/-! CLRS Exercises 2.1-4, 2.2-2, 2.2-4, 2.3-4 and 2.3-6, plus §2.2 exact costs. -/

namespace CLRS.GettingStarted

section Binary
/-- Each list is stored least significant bit first. -/
def bitValue (b : Bool) : Nat := if b then 1 else 0

def binaryValue : List Bool → Nat
  | [] => 0
  | b :: bs => bitValue b + 2 * binaryValue bs

def addBitsCarry (carry : Bool) : List Bool → List Bool → Option (List Bool)
  | [], [] => some [carry]
  | a :: as, b :: bs =>
    let sum := bitValue a + bitValue b + bitValue carry
    (addBitsCarry (decide (2 ≤ sum)) as bs).map (fun out => decide (sum % 2 = 1) :: out)
  | _, _ => none

def addBits : List Bool → List Bool → Option (List Bool) := addBitsCarry false

private theorem bit_full_adder (a b c : Bool) :
    let n := bitValue a + bitValue b + bitValue c
    bitValue (decide (n % 2 = 1)) + 2 * bitValue (decide (2 ≤ n)) = n := by
  cases a <;> cases b <;> cases c <;> decide

theorem addBitsCarry_correct (as bs : List Bool) (carry : Bool)
    (hlen : as.length = bs.length) :
    ∃ cs, addBitsCarry carry as bs = some cs ∧ cs.length = as.length + 1 ∧
      binaryValue cs = binaryValue as + binaryValue bs + bitValue carry := by
  induction as generalizing bs carry with
  | nil =>
    cases bs with
    | nil => exact ⟨[carry], rfl, rfl, by simp [binaryValue]⟩
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      let sum := bitValue a + bitValue b + bitValue carry
      obtain ⟨cs, hcs, hl, hv⟩ := ih bs (decide (2 ≤ sum)) (by simpa using hlen)
      refine ⟨decide (sum % 2 = 1) :: cs, ?_, ?_, ?_⟩
      · change (addBitsCarry (decide (2 ≤ sum)) as bs).map _ = _
        rw [hcs]
        rfl
      · simp [hl]
      · have ha : bitValue (decide (sum % 2 = 1)) + 2 * bitValue (decide (2 ≤ sum)) = sum :=
          bit_full_adder a b carry
        simp only [binaryValue, hv]
        dsimp only [sum] at ha ⊢
        omega

/-- The output is exactly one bit longer and represents the sum. -/
theorem addBits_correct (as bs : List Bool) (hlen : as.length = bs.length) :
    ∃ cs, addBits as bs = some cs ∧ cs.length = as.length + 1 ∧
      binaryValue cs = binaryValue as + binaryValue bs := by
  simpa only [addBits, bitValue, Bool.false_eq_true, if_false, Nat.add_zero] using
    addBitsCarry_correct as bs false hlen

end Binary

section Costs
variable {α κ : Type*} [LinearOrder κ]

/-- Line weights of the RAM cost accounting in §2.2, omitting the comment. -/
structure InsertionLineCost where
  outerTest : Nat
  readKey : Nat
  setIndex : Nat
  whileTest : Nat
  shift : Nat
  decrement : Nat
  writeKey : Nat

def InsertionLineCost.total (cost : InsertionLineCost) (n shifts : Nat) : Nat :=
  let passes := n - 1
  cost.outerTest * (passes + 1) + cost.readKey * passes + cost.setIndex * passes +
    cost.whileTest * (passes + shifts) + cost.shift * shifts +
    cost.decrement * shifts + cost.writeKey * passes

def insertionRAMTime (key : α → κ) (cost : InsertionLineCost) (xs : List α) : Nat :=
  cost.total xs.length (insertionShiftCount key xs)

theorem InsertionLineCost.total_mono (cost : InsertionLineCost) (n : Nat) {s t : Nat}
    (h : s ≤ t) : cost.total n s ≤ cost.total n t := by
  simp only [InsertionLineCost.total]
  have ht := Nat.mul_le_mul_left cost.whileTest (Nat.add_le_add_left h (n - 1))
  have hs := Nat.mul_le_mul_left cost.shift h
  have hd := Nat.mul_le_mul_left cost.decrement h
  omega

theorem insertionRAMTime_best_eq (key : α → κ) (cost : InsertionLineCost) (xs : List α)
    (hs : xs.Pairwise (fun a b => key a ≤ key b)) :
    insertionRAMTime key cost xs = cost.total xs.length 0 := by
  rw [insertionRAMTime, insertionShiftCount_sorted key xs hs]

theorem insertionRAMTime_best_lower (key : α → κ) (cost : InsertionLineCost)
    (xs : List α) : cost.total xs.length 0 ≤ insertionRAMTime key cost xs :=
  cost.total_mono _ (Nat.zero_le _)

theorem insertionRAMTime_worst_upper (key : α → κ) (cost : InsertionLineCost)
    (xs : List α) :
    insertionRAMTime key cost xs ≤ cost.total xs.length (xs.length * (xs.length - 1) / 2) := by
  apply cost.total_mono
  have h := insertionShiftCount_le key xs
  omega

theorem insertionRAMTime_reverse_eq (key : α → κ) (cost : InsertionLineCost) (xs : List α)
    (hs : xs.Pairwise (fun a b => key b < key a)) :
    insertionRAMTime key cost xs = cost.total xs.length (xs.length * (xs.length - 1) / 2) := by
  have h := insertionShiftCount_reverse key xs hs
  have he : insertionShiftCount key xs = xs.length * (xs.length - 1) / 2 := by omega
  rw [insertionRAMTime, he]


def InsertionLineCost.sum (c : InsertionLineCost) : Nat :=
  c.outerTest + c.readKey + c.setIndex + c.whileTest + c.shift + c.decrement + c.writeKey

private theorem total_le_of_counts (c : InsertionLineCost) (n shifts bound : Nat)
    (houter : n - 1 + 1 ≤ bound) (hinner : n - 1 + shifts ≤ bound) :
    c.total n shifts ≤ c.sum * bound := by
  have hp : n - 1 ≤ bound := by omega
  have hs : shifts ≤ bound := by omega
  have ha := Nat.mul_le_mul_left c.outerTest houter
  have hb := Nat.mul_le_mul_left c.readKey hp
  have hc := Nat.mul_le_mul_left c.setIndex hp
  have hd := Nat.mul_le_mul_left c.whileTest hinner
  have he := Nat.mul_le_mul_left c.shift hs
  have hf := Nat.mul_le_mul_left c.decrement hs
  have hg := Nat.mul_le_mul_left c.writeKey hp
  simp only [InsertionLineCost.total, InsertionLineCost.sum, Nat.add_mul]
  omega

private theorem insertionSquare_split (n : Nat) (hn : 0 < n) :
    n * (n - 1) + n = n ^ 2 := by
  have h : n - 1 + 1 = n := by omega
  calc
    _ = n * (n - 1 + 1) := by simp only [Nat.mul_add, Nat.mul_one]
    _ = n ^ 2 := by rw [h, Nat.pow_two]

theorem insertionRAMTime_sorted_linear (key : α → κ) (c : InsertionLineCost)
    (hc : 0 < c.outerTest) (xs : List α) (hn : 0 < xs.length)
    (hs : xs.Pairwise (fun a b => key a ≤ key b)) :
    xs.length ≤ insertionRAMTime key c xs ∧
      insertionRAMTime key c xs ≤ c.sum * xs.length := by
  rw [insertionRAMTime_best_eq key c xs hs]
  refine ⟨?_, total_le_of_counts c _ _ _ (by omega) (by omega)⟩
  have h := Nat.mul_le_mul_right xs.length hc
  rw [Nat.one_mul] at h
  have hp : xs.length - 1 + 1 = xs.length := by omega
  simp only [InsertionLineCost.total, hp]
  omega

theorem insertionRAMTime_quadratic_upper (key : α → κ) (c : InsertionLineCost)
    (xs : List α) (hn : 0 < xs.length) :
    insertionRAMTime key c xs ≤ c.sum * xs.length ^ 2 := by
  have h := insertionShiftCount_le key xs
  have hsplit := insertionSquare_split xs.length hn
  unfold insertionRAMTime
  exact total_le_of_counts c _ _ _ (by omega) (by omega)

theorem insertionRAMTime_reverse_quadratic_lower (key : α → κ) (c : InsertionLineCost)
    (hc : 0 < c.shift) (xs : List α) (hn : 2 ≤ xs.length)
    (hs : xs.Pairwise (fun a b => key b < key a)) :
    xs.length ^ 2 ≤ 4 * insertionRAMTime key c xs := by
  have he := insertionShiftCount_reverse key xs hs
  have hsplit := insertionSquare_split xs.length (by omega)
  have hp : xs.length ≤ xs.length * (xs.length - 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left xs.length (by omega : 1 ≤ xs.length - 1)
  have hm := Nat.mul_le_mul_right (insertionShiftCount key xs) hc
  rw [Nat.one_mul] at hm
  simp only [insertionRAMTime, InsertionLineCost.total, Nat.mul_add]
  omega

/-- A unit-cost recurrence for recursive insertion: solving the prefix costs
the previous time, then an insertion has one overhead plus its maximum shifts. -/
def recursiveInsertionWorst : Nat → Nat
  | 0 => 0
  | n + 1 => recursiveInsertionWorst n + n + 1

theorem recursiveInsertionWorst_exact (n : Nat) :
    2 * recursiveInsertionWorst n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [recursiveInsertionWorst, Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add,
      Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

/-- A binary search for the position cannot speed up the individual moves.
A cost model charging at least one operation per shift is quadratic on a
strictly descending input, even if finding the position is free. -/
theorem binary_insertion_move_lower (key : α → κ) (xs : List α) (steps : Nat)
    (hs : xs.Pairwise (fun a b => key b < key a))
    (hmove : insertionShiftCount key xs ≤ steps) :
    xs.length * (xs.length - 1) ≤ 2 * steps := by
  rw [← insertionShiftCount_reverse key xs hs]
  omega

end Costs

/-! Exercise 2.2-4: a recognized instance can bypass the general procedure. -/

def withSpecialCase {I O : Type*} (special : I → Bool) (easy ordinary : I → O) (input : I) : O :=
  if special input then easy input else ordinary input

theorem withSpecialCase_correct {I O : Type*} (spec : I → O → Prop)
    (special : I → Bool) (easy ordinary : I → O)
    (he : ∀ i, special i = true → spec i (easy i))
    (ho : ∀ i, spec i (ordinary i)) :
    ∀ i, spec i (withSpecialCase special easy ordinary i) := by
  intro i
  unfold withSpecialCase
  split
  · exact he i ‹_›
  · exact ho i

end CLRS.GettingStarted
