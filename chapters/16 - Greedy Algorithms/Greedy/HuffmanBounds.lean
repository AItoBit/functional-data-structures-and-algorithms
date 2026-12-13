import Greedy.Huffman
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange

namespace CLRS.Greedy.Huffman

/-- Dual lower bound for near-uniform symbol weights. At 2^k leaves the
cardinality terms cancel, leaving the cost of the fixed-length code. -/
theorem nearUniform_lower (t : Tree) (m k : ℕ)
    (bounds : ∀ a ∈ leaves t, m ≤ a ∧ a ≤ 2*m) :
    k * weight t + (2*m) * (leaves t).length ≤ cost t + (2*m) * 2^k := by
  induction t generalizing k with
  | leaf a =>
    have h := (bounds a (by simp [leaves])).2
    have pow : k + 1 ≤ 2^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have h₁ := Nat.mul_le_mul_left k h
    have h₂ := Nat.mul_le_mul_left (2*m) pow
    simp only [leaves,List.length_singleton,weight,cost,Nat.mul_one,Nat.zero_add]
    rw [Nat.mul_add,Nat.mul_one] at h₂
    simpa only [Nat.mul_comm k (2*m)] using
      (calc k*a+2*m ≤ k*(2*m)+2*m := Nat.add_le_add_right h₁ _
            _ = (2*m)*k+2*m := by rw [Nat.mul_comm k (2*m)]
            _ ≤ (2*m)*2^k := h₂)
  | fork l r il ir =>
    have hl : ∀ a ∈ leaves l, m ≤ a ∧ a ≤ 2*m := fun a hm => bounds a (List.mem_append_left _ hm)
    have hr : ∀ a ∈ leaves r, m ≤ a ∧ a ≤ 2*m := fun a hm => bounds a (List.mem_append_right _ hm)
    cases k with
    | zero =>
      have wl : m ≤ weight l := by
        cases e : leaves l with
        | nil => exact (leaves_nonempty l e).elim
        | cons a xs =>
          have := (hl a (by simp [e])).1
          rw [weight_sum,e,List.sum_cons]; omega
      have wr : m ≤ weight r := by
        cases e : leaves r with
        | nil => exact (leaves_nonempty r e).elim
        | cons a xs =>
          have := (hr a (by simp [e])).1
          rw [weight_sum,e,List.sum_cons]; omega
      have pl := il 0 hl
      have pr := ir 0 hr
      simp only [Nat.zero_mul,pow_zero,Nat.mul_one,Nat.zero_add,weight,cost,leaves,List.length_append,Nat.mul_add] at *
      omega
    | succ k =>
      have pl := il k hl
      have pr := ir k hr
      simp only [weight,cost,leaves,List.length_append]
      rw [Nat.add_mul, one_mul, Nat.mul_add,
          Nat.mul_add (2*m), pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      omega

theorem fixedLength_lower (t : Tree) (m k : ℕ) (n : (leaves t).length = 2^k)
    (bounds : ∀ a ∈ leaves t, m ≤ a ∧ a ≤ 2*m) : k * weight t ≤ cost t := by
  have h := nearUniform_lower t m k bounds
  rw [n] at h
  omega

def balanced : ℕ → List ℕ → Tree
  | 0, xs => .leaf (xs.headD 0)
  | k+1, xs => .fork (balanced k (xs.take (2^k))) (balanced k (xs.drop (2^k)))

theorem balanced_spec (k : ℕ) (xs : List ℕ) (h : xs.length = 2^k) :
    leaves (balanced k xs) = xs ∧ cost (balanced k xs) = k * xs.sum := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have : xs = [] := by simpa using h
      subst xs
      simp [balanced,leaves,cost]
  | succ k ih =>
    rw [pow_succ] at h
    have lenl : (xs.take (2^k)).length = 2^k := by rw [List.length_take,min_eq_left]; omega
    have lenr : (xs.drop (2^k)).length = 2^k := by rw [List.length_drop]; omega
    obtain ⟨hl,cl⟩ := ih _ lenl
    obtain ⟨hr,cr⟩ := ih _ lenr
    have sum : (xs.take (2^k)).sum + (xs.drop (2^k)).sum = xs.sum := by
      rw [← List.sum_append, List.take_append_drop]
    refine ⟨by simp [balanced,leaves,hl,hr],?_⟩
    simp only [balanced,cost,cl,cr,weight_sum,hl,hr,Nat.succ_mul]
    rw [← sum,Nat.mul_add]
    omega

/-- Exercise 16.3-8, in particular k=8 and 256 observed characters.
The weak factor-two bound already suffices for equality in cost. -/
theorem nearUniform_optimum (xs : List ℕ) (m k : ℕ) (n : xs.length = 2^k)
    (bounds : ∀ a ∈ xs, m ≤ a ∧ a ≤ 2*m) :
    cost (encode xs) = k * xs.sum := by
  have hn : xs ≠ [] := by
    intro e
    subst xs
    simpa using n.symm
  obtain ⟨p,o⟩ := encode_optimal xs hn
  obtain ⟨bc,bt⟩ := balanced_spec k xs n
  apply le_antisymm
  · rw [← bt]
    exact o _ (by rw [bc])
  · have h := fixedLength_lower (encode xs) m k (p.length_eq.trans n)
      (fun a ha => bounds a (p.mem_iff.mp ha))
    simpa [weight_sum,p.sum_eq] using h

/-- For a fixed number 2^k of equally likely files, any binary prefix
tree needs mean length at least k. The natural inequality avoids division. -/
theorem uniform_prefix_cost (t : Tree) (k : ℕ) (n : (leaves t).length = 2^k)
    (ones : ∀ a ∈ leaves t, a = 1) : k * 2^k ≤ cost t := by
  have h := fixedLength_lower t 1 k n (fun a ha => by rw [ones a ha]; decide)
  have al (xs : List ℕ) (all : ∀ a ∈ xs, a = 1) : xs.sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.sum_cons, all x (by simp), ih (fun a ha => all a (List.mem_cons_of_mem _ ha))]
      simp [Nat.add_comm]
  have ws := al (leaves t) ones
  simpa [weight_sum,ws,n] using h

end CLRS.Greedy.Huffman
