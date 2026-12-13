import Amortized.Potential
import Mathlib.Data.Nat.Log

namespace CLRS.Amortized.Counter

def ones : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0)+ones bs

def inc : List Bool → List Bool × ℕ
  | [] => ([],0)
  | false::bs => (true::bs,1)
  | true::bs => let r := inc bs; (false::r.1,r.2+1)

def dec : List Bool → List Bool × ℕ
  | [] => ([],0)
  | true::bs => (false::bs,1)
  | false::bs => let r := dec bs; (true::r.1,r.2+1)

theorem inc_size (bs : List Bool) : (inc bs).1.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [inc,ih]

theorem ones_le (bs : List Bool) : ones bs ≤ bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ones] <;> omega

theorem inc_credit (bs : List Bool) :
    (inc bs).2 + ones (inc bs).1 ≤ ones bs + 2 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [inc,ones] <;> omega

def increase (bs : List Bool) (_ : Unit) := inc bs

theorem inc_bound (bs : List Bool) (ops : List Unit) :
    (total increase bs ops).2 ≤ 2*ops.length+ones bs := by
  have act (s : List Bool) (o : Unit) :
      charge (fun x : List Bool => (ones x : ℤ)) increase s o ≤ 2 := by
    have := inc_credit s
    simp only [charge,increase]
    omega
  have b := bounded_accounting _ _ _ act bs ops
  rw [telescoping] at b
  change ((total increase bs ops).2 : ℤ) + (ones (total increase bs ops).1 : ℤ) - ones bs ≤
    2 * (ops.length : ℤ) at b
  have h : ((total increase bs ops).2 : ℤ) ≤ 2*(ops.length : ℤ)+ones bs := by omega
  exact_mod_cast h

theorem dec_all_false (k : ℕ) : dec (List.replicate k false) = (List.replicate k true,k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,dec,ih]

theorem inc_all_true (k : ℕ) : inc (List.replicate k true) = (List.replicate k false,k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,inc,ih]

def alternating : Bool → ℕ → List Bool
  | _,0 => []
  | first,n+1 => first :: alternating (!first) n

def upDown (s : List Bool) (up : Bool) := if up then inc s else dec s

theorem alternating_expensive (k n : ℕ) (b : Bool) :
    (total upDown (List.replicate k b) (alternating b n)).2 = n*k := by
  induction n generalizing b with
  | zero => simp [alternating,total]
  | succ n ih =>
    cases b
    · simp [total,alternating,upDown,dec_all_false,ih,Nat.succ_mul,add_comm]
    · simp [total,alternating,upDown,inc_all_true,ih,Nat.succ_mul,add_comm]

/-- Active bits end at the highest one. Higher backing cells are already
zero. An overflow extends the active prefix by exactly one cell. -/
def incActive : List Bool → List Bool × ℕ
  | [] => ([true],1)
  | false::bs => (true::bs,1)
  | true::bs => let r := incActive bs; (false::r.1,r.2+1)

theorem active_growth (bs : List Bool) :
    (incActive bs).1.length ≤ bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [incActive] ; omega

theorem active_credit (bs : List Bool) :
    (incActive bs).2 + ones (incActive bs).1 ≤ ones bs + 2 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [incActive,ones] <;> omega

def clear : List Bool → List Bool × ℕ
  | [] => ([],0)
  | _::bs => let r := clear bs; (false::r.1,r.2+1)

theorem clear_exact (bs : List Bool) :
    clear bs = (List.replicate bs.length false,bs.length) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [clear,ih,List.replicate_succ]

inductive ResetOp where
  | inc | reset

def resetStep (s : List Bool) : ResetOp → List Bool × ℕ
  | .inc => incActive s
  | .reset => ([],(clear s).2)

def credit (s : List Bool) : ℤ := ones s + (s.length : ℤ)

theorem reset_charge (s : List Bool) (o : ResetOp) :
    charge credit resetStep s o ≤ 3 := by
  cases o with
  | inc =>
    have wg := active_growth s
    have wc := active_credit s
    simp only [charge,resetStep,credit]
    omega
  | reset => simp [charge,resetStep,credit,clear_exact,ones]

theorem reset_work (ops : List ResetOp) :
    (total resetStep [] ops).2 ≤ 3*ops.length :=
  bounded_work credit resetStep 3 reset_charge [] ops (by simp [credit,ones]; omega)

def lowValue : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * lowValue bs

theorem low_bound (bs : List Bool) : lowValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [lowValue,pow_succ] <;> omega

theorem value_carry (bs : List Bool) :
    lowValue (inc bs).1 + (if ones bs = bs.length then 2^bs.length else 0) =
      lowValue bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · have h := ones_le bs
      have ne : ones bs ≠ bs.length+1 := by omega
      simp [ones,inc,lowValue,ne]; omega
    · have e : (1+ones bs = bs.length+1) ↔ ones bs = bs.length := by omega
      simp only [ones,if_true,List.length_cons,e,inc,lowValue,if_false,pow_succ]
      split at ih <;> split <;> simp_all <;> omega

theorem value_increment (bs : List Bool) :
    lowValue (inc bs).1 = (lowValue bs+1) % (2^bs.length) := by
  have bound := low_bound (inc bs).1
  rw [inc_size] at bound
  have eq := value_carry bs
  by_cases h : ones bs = bs.length
  · rw [if_pos h] at eq
    rw [← eq, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    exact (Nat.mod_eq_of_lt bound).symm
  · rw [if_neg h,Nat.add_zero] at eq
    rw [← eq,Nat.mod_eq_of_lt bound]

theorem low_injective {a b : List Bool} (h : a.length = b.length)
    (e : lowValue a = lowValue b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have len : a.length = b.length := by simpa using h
      cases x <;> cases y <;> simp [lowValue] at e
      · simp [ih len (by omega)]
      · omega
      · omega
      · simp [ih len (by omega)]

end CLRS.Amortized.Counter
