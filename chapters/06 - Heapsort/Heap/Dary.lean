import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Array formulas and priority operations for d-ary heaps. The root is
at zero, and valid indices form an initial segment. -/
namespace CLRS.Heap.Dary

def parent (d i : ℕ) := (i-1)/d
def child (d i j : ℕ) := d*i+1+j

theorem parent_lt {d i : ℕ} (hi : 0 < i) : parent d i < i :=
  (Nat.div_le_self _ _).trans_lt (by omega)

theorem parent_child {d i j : ℕ} (hj : j < d) : parent d (child d i j) = i := by
  unfold parent child
  rw [show d*i+1+j-1 = j+d*i by omega, Nat.add_mul_div_left _ _ (by omega)]
  simp [Nat.div_eq_of_lt hj]

theorem child_parent {d i : ℕ} (_hd : 0 < d) (hi : 0 < i) :
    child d (parent d i) ((i-1)%d) = i := by
  unfold child parent
  have h := Nat.mod_add_div (i-1) d
  omega

def depth (d : ℕ) (i : ℕ) : ℕ :=
  if hi : 0 < i then 1 + depth d (parent d i) else 0
termination_by i
decreasing_by exact parent_lt hi

def first (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => d * first d k + 1

theorem depth_ge_iff {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    k ≤ depth d i ↔ first d k ≤ i := by
  induction k generalizing i with
  | zero => simp [first]
  | succ k ih =>
    by_cases hi : 0 < i
    · rw [depth, dif_pos hi, first]
      rw [show k+1 ≤ 1 + depth d (parent d i) ↔ k ≤ depth d (parent d i) by omega, ih]
      unfold parent
      rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
      omega
    · rw [depth,dif_neg hi,first]
      omega

/-- Transformed level boundaries give an exact height using the integer
logarithm, including the singleton case. -/
theorem first_power {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (d-1) * first d k + 1 = d^k := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    rw [first, pow_succ, ← ih]
    have h : d-1+1 = d := by omega
    calc
      _ = d * ((d-1)*first d k) + (d-1+1) := by ring
      _ = _ := by rw [h]; ring

theorem depth_log {d : ℕ} (hd : 1 < d) (i : ℕ) :
    depth d i = Nat.log d ((d-1)*i+1) := by
  apply le_antisymm
  · apply Nat.le_log_of_pow_le hd
    rw [← first_power hd.le]
    gcongr
    exact (depth_ge_iff (by omega) _ _).mp le_rfl
  · apply (depth_ge_iff (by omega) _ _).mpr
    have h := Nat.pow_log_le_self d (x := (d-1)*i+1) (by omega)
    rw [← first_power hd.le] at h
    exact Nat.le_of_mul_le_mul_left (c := d-1) (by omega) (by omega)

variable {α : Type*} [LinearOrder α]

def IsHeap (d n : ℕ) (A : ℕ → α) : Prop :=
  ∀ i, 0 < i → i < n → A i ≤ A (parent d i)

def swap (A : ℕ → α) (i j : ℕ) : ℕ → α :=
  fun k => if k = i then A j else if k = j then A i else A k

omit [LinearOrder α] in
theorem swap_other (A : ℕ → α) {i j k : ℕ} (hi : k ≠ i) (hj : k ≠ j) :
    swap A i j k = A k := by simp [swap, hi,hj]

def up (d : ℕ) (A : ℕ → α) (i : ℕ) : (ℕ → α) × ℕ :=
  if h : 0 < i then
    let p := parent d i
    if A p < A i then
      let r := up d (swap A i p) p
      (r.1,r.2+1)
    else (A,0)
  else (A,0)
termination_by i
decreasing_by exact parent_lt h

theorem up_bound (d : ℕ) (A : ℕ → α) (i : ℕ) : (up d A i).2 ≤ depth d i := by
  induction i using Nat.strong_induction_on generalizing A with
  | h i ih =>
    rw [up,depth]
    by_cases h : 0 < i
    · simp only [dif_pos h]
      split_ifs
      swap
      · omega
      have := ih (parent d i) (parent_lt h) (swap A i (parent d i))
      omega
    · simp [h]

def insert (d n : ℕ) (A : ℕ → α) (key : α) := up d (Function.update A n key) n

def increase (d n i : ℕ) (A : ℕ → α) (key : α) :=
  if i < n ∧ A i ≤ key then some (up d (Function.update A i key) i) else none

theorem increase_error {d n i : ℕ} (A : ℕ → α) (key : α) :
    increase d n i A key = none ↔ n ≤ i ∨ key < A i := by
  unfold increase
  by_cases h : i < n <;> simp [h, not_lt.mp, not_le, and_comm]

/-- The incoming edge at i may fail. Its parent can replace the key at i
because the children of i are bounded by that parent's key. -/
def UpReady (d n i : ℕ) (A : ℕ → α) : Prop :=
  (∀ j, 0 < j → j < n → j ≠ i → A j ≤ A (parent d j)) ∧
  (∀ j, 0 < j → j < n → parent d j = i → 0 < i → A j ≤ A (parent d i))

theorem up_ready_step {d n i : ℕ} {A : ℕ → α}
    (hi : 0 < i) (hin : i < n) (hr : UpReady d n i A)
    (hlt : A (parent d i) < A i) :
    UpReady d n (parent d i) (swap A i (parent d i)) := by
  let p := parent d i
  have hp : p < i := parent_lt hi
  change A p < A i at hlt
  change UpReady d n p (swap A i p)
  constructor
  · intro j hj hjn hjp
    by_cases hji : j = i
    · subst j
      simp [swap,p,hp.ne,hp.ne',hlt.le]
    rw [swap_other A hji hjp]
    by_cases hpi : parent d j = i
    · rw [hpi]; simpa [swap] using hr.2 j hj hjn hpi hi
    by_cases hpp : parent d j = p
    · have h := hr.1 j hj hjn hji
      rw [hpp] at h ⊢
      simpa [swap,hp.ne] using h.trans hlt.le
    rw [swap_other A hpi hpp]
    exact hr.1 j hj hjn hji
  · intro j hj hjn hjp hp0
    have hpp : parent d p < p := parent_lt hp0
    have h := hr.1 p hp0 (hp.trans hin) hp.ne
    rw [swap_other A (hpp.trans hp).ne hpp.ne]
    by_cases hji : j = i
    · subst j
      simpa [swap] using h
    · have hjp' : j ≠ p := fun e => (parent_lt (d:=d) hj).ne (by omega)
      rw [swap_other A hji hjp']
      exact (hjp ▸ hr.1 j hj hjn hji).trans h

theorem up_correct {d n i : ℕ} {A : ℕ → α}
    (hin : i < n) (hr : UpReady d n i A) :
    IsHeap d n (up d A i).1 := by
  induction i using Nat.strong_induction_on generalizing A with
  | h i ih =>
    rw [up]
    by_cases hi : 0 < i
    · simp only [dif_pos hi]
      split
      · next h => exact ih _ (parent_lt hi) ((parent_lt hi).trans hin) (up_ready_step hi hin hr h)
      · next h =>
        intro j hj hjn
        by_cases e : j = i
        · subst j
          exact le_of_not_gt h
        · exact hr.1 j hj hjn e
    · simp only [dif_neg hi]
      exact fun j hj hjn => hr.1 j hj hjn (by omega)

theorem insert_correct {d n : ℕ} {A : ℕ → α} (h : IsHeap d n A) (key : α) :
    IsHeap d (n+1) (insert d n A key).1 := by
  apply up_correct (Nat.lt_succ_self _)
  constructor
  · intro j hj hjn hne
    have hlt : j < n := by omega
    simpa [Function.update_of_ne hne,Function.update_of_ne ((parent_lt hj).trans hlt).ne] using h j hj hlt
  · intro j hj hjn hjp _
    have := parent_lt (d:=d) hj
    omega

theorem increase_correct {d n i : ℕ} {A : ℕ → α} (h : IsHeap d n A)
    (hin : i < n) (key : α) (hk : A i ≤ key) :
    ∃ B t, increase d n i A key = some (B,t) ∧ IsHeap d n B ∧ t ≤ depth d i := by
  refine ⟨(up d (Function.update A i key) i).1,(up d (Function.update A i key) i).2, ?_,up_correct hin ?_,up_bound _ _ _⟩
  · simp [increase,hin,hk]
  constructor
  · intro j hj hjn hne
    rw [Function.update_of_ne hne]
    by_cases he : parent d j = i
    · rw [he,Function.update_self]
      exact (he ▸ h j hj hjn).trans hk
    · rw [Function.update_of_ne he]
      exact h j hj hjn
  · intro j hj hjn he hi
    rw [Function.update_of_ne (show j ≠ i by have := parent_lt (d:=d) hj; omega),
      Function.update_of_ne (parent_lt hi).ne]
    exact (he ▸ h j hj hjn).trans (h i hi hin)

end CLRS.Heap.Dary
