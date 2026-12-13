import Mathlib.Data.Nat.Log
import VEB.Tree
import VEB.Preliminary

namespace CLRS.VEB.Variants

open VanEmdeBoas

/-- Auxiliary direct-address payload lists support constant indexed presence
queries and multiplicities. Only a transition between zero and one payload
changes the vEB key set. -/
structure Indexed (α : Type) where
  width : ℕ
  keys : Tree
  payload : Preliminary.Table α

def empty (w : ℕ) : Indexed α :=
  ⟨w,.empty,Preliminary.empty (2^w)⟩

def member (s : Indexed α) (key : ℕ) : Bool :=
  Preliminary.member s.payload key

def insert (s : Indexed α) (key : ℕ) (p : α) : Indexed α :=
  if key < s.payload.size then
    ⟨s.width, if member s key then s.keys else VanEmdeBoas.insert s.width s.keys key,
      Preliminary.insert s.payload key p⟩
  else s

def eraseOne (s : Indexed α) (key : ℕ) : Indexed α :=
  match Preliminary.values s.payload key with
  | [] => s
  | [_] => ⟨s.width, VanEmdeBoas.erase s.width s.keys key, Preliminary.eraseOne s.payload key⟩
  | _::_:: _ => ⟨s.width,s.keys,Preliminary.eraseOne s.payload key⟩

theorem inserted_payload (s : Indexed α) (key : ℕ) (p : α) (h : key < s.payload.size) :
    Preliminary.values (insert s key p).payload key = p :: Preliminary.values s.payload key := by
  simp [insert,h,Preliminary.values_insert,h]

theorem another_payload_no_new_key (s : Indexed α) (key : ℕ) (p : α)
    (h : key < s.payload.size) (seen : member s key = true) :
    (insert s key p).keys = s.keys := by simp [insert,h,seen]

/-- Unchecked deletion of an absent key can erase a singleton. -/
theorem unchecked_absent_delete :
    VanEmdeBoas.erase 4 (singleton 3) 2 = .empty := by
  change VanEmdeBoas.erase 4 (.node 3 3 .empty []) 2 = _
  rw [VanEmdeBoas.erase.eq_def]
  simp

/-- An unchecked duplicate of an external minimum is entered in its cluster. -/
theorem unchecked_duplicate :
    VanEmdeBoas.insert 4 (singleton 3) 3 =
      .node 3 3 (singleton 0) [(0,singleton 3)] := by
  change VanEmdeBoas.insert 4 (.node 3 3 .empty []) 3 = _
  rw [VanEmdeBoas.insert.eq_def]
  have h : high 4 3 = 0 := by decide
  have l : low 4 3 = 3 := by decide
  simp [h,l,cluster,setCluster,VanEmdeBoas.singleton]
  rw [VanEmdeBoas.insert.eq_def]
  rfl

/-- Width trace for a fixed unequal split. Each recursive choice has
width at most (k−1)/k times the current width. -/
inductive Shrinks (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | done (w : ℕ) : Shrinks k w w 0
  | step : b ≤ a → k*b ≤ (k-1)*a → Shrinks k b z n → Shrinks k a z (n+1)

theorem shrink_account {k a z n : ℕ} (hk : 0 < k) (run : Shrinks k a z n) :
    z ≤ a ∧ k*z + n*z ≤ k*a := by
  induction run with
  | done w => simp
  | @step b a z n ba bound run ih =>
    obtain ⟨zb,credit⟩ := ih
    have e : (k-1)*a + a = k*a := by
      calc
        _ = (k-1+1)*a := by rw [Nat.add_mul, Nat.one_mul]
        _ = k*a := by congr 1; omega
    rw [Nat.add_mul]
    omega

theorem shrink_block {k a z : ℕ} (hk : 0 < k) (run : Shrinks k a z k) :
    2*z ≤ a := by
  have e := (shrink_account hk run).2
  have eq : k*z + k*z = k*(2*z) := by
    rw [Nat.two_mul, Nat.mul_add]
  rw [eq] at e
  exact Nat.le_of_mul_le_mul_left e hk

/-- Each complete block of `k` unequal recursive steps halves the width. -/
inductive Blocks (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | none (w : ℕ) : Blocks k w w 0
  | more : Shrinks k a b k → Blocks k b z q → Blocks k a z (q+1)

theorem blocks_width {k a z q : ℕ} (hk : 0 < k) (run : Blocks k a z q) :
    2^q*z ≤ a := by
  induction run with
  | none => simp
  | @more a b z q first tail ih =>
    have half := shrink_block hk first
    have e := Nat.mul_le_mul_left 2 ih
    rw [pow_succ, Nat.mul_comm (2^q) 2, Nat.mul_assoc]
    exact e.trans half

theorem unequal_blocks_log {k a z q : ℕ} (hk : 0 < k) (hz : 0 < z)
    (run : Blocks k a z q) : q ≤ Nat.log 2 a := by
  have h := blocks_width hk run
  have one : 1 ≤ z := hz
  have e := Nat.mul_le_mul_left (2^q) one
  rw [Nat.mul_one] at e
  exact Nat.le_log_of_pow_le (by decide) (e.trans h)

end CLRS.VEB.Variants
