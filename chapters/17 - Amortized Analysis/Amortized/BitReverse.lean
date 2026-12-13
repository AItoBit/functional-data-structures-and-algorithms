import Amortized.Counters

namespace CLRS.Amortized.BitReverse

open Counter

def highValue : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0)+highValue bs

theorem low_append_bit (bs : List Bool) (b : Bool) :
    lowValue (bs ++ [b]) = lowValue bs + (if b then 2^bs.length else 0) := by
  induction bs with
  | nil => cases b <;> rfl
  | cons a bs ih =>
    cases a <;> cases b <;> simp [lowValue,ih,pow_succ] <;> omega

theorem reversal (bs : List Bool) : highValue bs = lowValue bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [highValue,List.reverse_cons,low_append_bit,ih,add_comm]

/-- Mask is shifted by one bit per carry. The word value is maintained
throughout, so computing it never requires reading all its digits. -/
def tick : List Bool → ℕ → ℕ → ℕ
  | [], _, word => word
  | false::_, mask, word => word+mask
  | true::bs, mask, word => tick bs (mask/2) (word-mask)

theorem tick_correct (bs : List Bool) :
    tick bs (2^(bs.length-1)) (highValue bs) = highValue (inc bs).1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [tick,highValue,inc,add_comm]
    | true =>
      simp only [tick,highValue,inc,List.length_cons,Nat.add_sub_cancel,if_true,if_false,
        zero_add,Nat.add_sub_cancel_left]
      cases bs with
      | nil => rfl
      | cons c cs =>
        have eq : 2 ^ (c::cs).length / 2 = 2 ^ ((c::cs).length-1) := by
          simp [List.length_cons,pow_succ]
        rw [eq,ih]
        simp

/-- Generate the next numerical index and carry state together. The word mask
is calculated once; each subsequent mask change is a single right shift. -/
def emit (mask : ℕ) : ℕ → List Bool → ℕ → List ℕ × ℕ
  | 0, _, _ => ([],0)
  | n+1, bs, word =>
    let b := inc bs
    let r := emit mask n b.1 (tick bs mask word)
    (word :: r.1, 1 + 2*b.2 + r.2)

def digits : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n+1, bs => bs :: digits n (inc bs).1

@[simp] theorem digits_length (n : ℕ) (bs : List Bool) : (digits n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem digits_width (n : ℕ) (bs z : List Bool) (h : z ∈ digits n bs) :
    z.length = bs.length := by
  induction n generalizing bs with
  | zero => simp [digits] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · rfl
    · exact (ih _ ht).trans (inc_size bs)

theorem emit_values (n : ℕ) (bs : List Bool) :
    (emit (2^(bs.length-1)) n bs (highValue bs)).1 = (digits n bs).map highValue := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    have e := ih (inc bs).1
    rw [inc_size] at e
    simp [emit,digits,tick_correct,e]

theorem emit_work (n : ℕ) (bs : List Bool) (word mask : ℕ) :
    (emit mask n bs word).2 = n + 2*(total increase bs (List.replicate n ())).2 := by
  induction n generalizing bs word with
  | zero => rfl
  | succ n ih =>
    simp [emit,ih,List.replicate_succ,total,increase]
    omega

theorem emit_linear (n k : ℕ) :
    (emit (2^(k-1)) n (List.replicate k false) 0).2 ≤ 5*n := by
  have zero : ones (List.replicate k false) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ones,ih]
  have b := inc_bound (List.replicate k false) (List.replicate n ())
  rw [emit_work]
  simp [zero] at b
  omega

theorem digit_at (n i : ℕ) (bs : List Bool) (hi : i < n) :
    lowValue ((digits n bs)[i]'(by simpa using hi)) =
      (lowValue bs+i) % 2^bs.length := by
  induction n generalizing i bs with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [digits,Nat.mod_eq_of_lt (low_bound bs)]
    | succ i =>
      have q := ih i (inc bs).1 (by omega)
      simp only [inc_size,value_increment] at q
      simp only [digits,List.getElem_cons_succ]
      rw [q, Nat.mod_add_mod]
      congr 1
      omega

@[simp] theorem zero_low (k : ℕ) : lowValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,lowValue,ih]

def indices (k : ℕ) :=
  emit (2^(k-1)) (2^k) (List.replicate k false) 0

@[simp] theorem zero_high (k : ℕ) : highValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,highValue,ih]

theorem indices_values (k : ℕ) :
    (indices k).1 = (digits (2^k) (List.replicate k false)).map highValue := by
  simpa [indices] using emit_values (2^k) (List.replicate k false)

theorem indices_spec (k i : ℕ) (h : i < 2^k) :
    ∃ b : List Bool, b.length = k ∧ lowValue b = i ∧
      (indices k).1[i]? = some (lowValue b.reverse) := by
  let z := List.replicate k false
  let b := (digits (2^k) z)[i]'(by simpa using h)
  have w := digits_width (2^k) z b (List.getElem_mem ..)
  have v := digit_at (2^k) i z h
  have e : (indices k).1[i]? = some (highValue b) := by
    rw [indices_values,List.getElem?_map]
    have hi : i < (digits (2^k) z).length := by simpa using h
    rw [show (digits (2^k) z)[i]? = some b from List.getElem?_eq_getElem hi]
    rfl
  exact ⟨b,by simpa [z] using w,by simpa [z,Nat.mod_eq_of_lt h] using v,by simpa [reversal] using e⟩

/-- Writing each target slot from the corresponding reversed input slot
performs the permutation with a separate output buffer. -/
def permute (k : ℕ) (input : Array α) : List (Option α) :=
  (indices k).1.map fun i => input[i]?

theorem permutation_at (k i : ℕ) (input : Array α) (h : i < 2^k) :
    ∃ b : List Bool, b.length = k ∧ lowValue b = i ∧
      (permute k input)[i]? = some (input[lowValue b.reverse]?) := by
  obtain ⟨b,width,value,idx⟩ := indices_spec k i h
  exact ⟨b,width,value,by simp [permute,idx]⟩

theorem work_linear (k : ℕ) : (indices k).2 + (indices k).1.length ≤ 6*2^k := by
  have h := emit_linear (2^k) k
  rw [indices_values]
  simp only [List.length_map,digits_length]
  unfold indices
  omega

theorem exercise_four :
    (indices 4).1 = [0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15] := by decide

end CLRS.Amortized.BitReverse
