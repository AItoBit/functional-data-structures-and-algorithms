import Amortized.BitReverse

namespace CLRS.Amortized.BitReverse

open Counter

/-- Decode exactly the indicated number of low-order bits. -/
def decode : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, i => decide (i%2 = 1) :: decode k (i/2)

@[simp] theorem decode_length (k i : ℕ) : (decode k i).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [decode,ih]

theorem decode_value (k i : ℕ) (h : i < 2^k) : lowValue (decode k i) = i := by
  induction k generalizing i with
  | zero =>
    simp at h
    simp [decode,lowValue,h]
  | succ k ih =>
    have h' : i/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    simp only [decode,lowValue,ih _ h',decide_eq_true_eq]
    split <;> omega

theorem decode_unique (k i : ℕ) (h : i < 2^k) (bs : List Bool)
    (len : bs.length = k) (v : lowValue bs = i) : decode k i = bs :=
  low_injective (by simpa using len.symm) ((decode_value k i h).trans v.symm)

/-- A fresh reversal for each index, using exactly one pass over its bits. -/
def rev (k i : ℕ) : ℕ := highValue (decode k i)

theorem rev_bound (k i : ℕ) : rev k i < 2^k := by
  simpa [rev,reversal] using low_bound ((decode k i).reverse)

theorem rev_involutive (k i : ℕ) (h : i < 2^k) : rev k (rev k i) = i := by
  have e : decode k (rev k i) = (decode k i).reverse :=
    decode_unique k (rev k i) (rev_bound k i) _ (by simp) (by simp [rev,reversal])
  unfold rev at ⊢
  change highValue (decode k (rev k i)) = i
  rw [e,reversal,List.reverse_reverse,decode_value k i h]

/-- The reversal on valid indices is a permutation whose inverse is itself. -/
def reversalEquiv (k : ℕ) : Fin (2^k) ≃ Fin (2^k) where
  toFun i := ⟨rev k i,rev_bound k i⟩
  invFun i := ⟨rev k i,rev_bound k i⟩
  left_inv i := Fin.ext (rev_involutive k i i.isLt)
  right_inv i := Fin.ext (rev_involutive k i i.isLt)

/-- One independent reversal and output write per element. The charge counts a
decode visit, a value visit and a constant amount of overhead per index. -/
def naive (k : ℕ) (input : Array α) : List (Option α) × ℕ :=
  (List.ofFn (fun i : Fin (2^k) => input[rev k i]?), (2*k+1)*2^k)

theorem naive_at (k i : ℕ) (input : Array α) (h : i < 2^k) :
    (naive k input).1[i]? = some input[rev k i]? := by
  simp [naive,h]

theorem naive_work (k : ℕ) (input : Array α) (h : 0 < k) :
    (naive k input).2 ≤ 3*(2^k*k) := by
  have q := Nat.mul_le_mul_right (2^k) (show 2*k+1 ≤ 3*k by omega)
  simpa [naive,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q

theorem permute_rev_at (k i : ℕ) (input : Array α) (h : i < 2^k) :
    (permute k input)[i]? = some input[rev k i]? := by
  obtain ⟨b,len,v,e⟩ := permutation_at k i input h
  have q := decode_unique k i h b len v
  simpa [rev,reversal,q] using e

end CLRS.Amortized.BitReverse
