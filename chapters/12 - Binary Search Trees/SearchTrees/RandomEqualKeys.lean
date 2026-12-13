import SearchTrees.EqualKeys
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CLRS.SearchTrees.EqualKeys

open TreeSort

/-- A random descent chooses a branch with probability one half at every
occupied node. This continuation fold computes exact expectations on the
finite branching tree of coin outcomes. -/
def fairInsertMean : Tree ℕ → (Tree ℕ → ℕ → ℚ) → ℚ
  | .empty, f => f (.node .empty 0 .empty) 0
  | .node l _ r, f =>
    (fairInsertMean l (fun l' c => f (.node l' 0 r) (c+1)) +
      fairInsertMean r (fun r' c => f (.node l 0 r') (c+1))) / 2

def meanVisits (t : Tree ℕ) := fairInsertMean t (fun _ c => c)

theorem mean_mono (t : Tree ℕ) (f g : Tree ℕ → ℕ → ℚ)
    (h : ∀ u c, size u = size t + 1 → f u c ≤ g u c) :
    fairInsertMean t f ≤ fairInsertMean t g := by
  induction t generalizing f g with
  | empty => exact h _ _ rfl
  | node l x r il ir =>
    rw [fairInsertMean, fairInsertMean]
    have hl := il (fun l' c => f (.node l' 0 r) (c+1))
      (fun l' c => g (.node l' 0 r) (c+1))
      (fun u c hu => h _ _ (by simp [size,hu]; omega))
    have hr := ir (fun r' c => f (.node l 0 r') (c+1))
      (fun r' c => g (.node l 0 r') (c+1))
      (fun u c hu => h _ _ (by simp [size,hu]; omega))
    linarith

theorem mean_shift (t : Tree ℕ) (f : Tree ℕ → ℕ → ℚ) (a : ℚ) :
    fairInsertMean t (fun u c => f u c + a) = fairInsertMean t f + a := by
  induction t generalizing f with
  | empty => rfl
  | node l x r il ir =>
    rw [fairInsertMean, fairInsertMean,
      il (fun l' c => f (.node l' 0 r) (c+1)),
      ir (fun r' c => f (.node l 0 r') (c+1))]
    ring

theorem meanVisits_node (l r : Tree ℕ) (x : ℕ) :
    meanVisits (.node l x r) = 1 + (meanVisits l + meanVisits r) / 2 := by
  unfold meanVisits
  rw [fairInsertMean]
  simp only [Nat.cast_add, Nat.cast_one, mean_shift]
  ring

theorem meanVisits_size (t : Tree ℕ) : meanVisits t ≤ size t := by
  induction t with
  | empty => norm_num [meanVisits,fairInsertMean,size]
  | node l x r il ir =>
    rw [meanVisits_node]
    simp only [size, Nat.cast_add, Nat.cast_one]
    have hl : (0 : ℚ) ≤ size l := by positivity
    have hr : (0 : ℚ) ≤ size r := by positivity
    linarith

/-- Uniform in the shape already built. The residual tail decreases
geometrically after k branch choices. -/
theorem meanVisits_cut (t : Tree ℕ) (k : ℕ) :
    meanVisits t ≤ (k : ℚ) + (size t : ℚ) / 2 ^ k := by
  induction k generalizing t with
  | zero => simpa using meanVisits_size t
  | succ k ih =>
    cases t with
    | empty => simp [meanVisits,fairInsertMean,size]; positivity
    | node l x r =>
      have hl := ih l
      have hr := ih r
      rw [meanVisits_node, size, pow_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      have h0 : (0 : ℚ) ≤ 1 / (2 ^ k * 2) := by positivity
      have E : (((size l : ℚ) + size r + 1) / (2 ^ k * 2)) =
          ((size l : ℚ) / 2^k + (size r : ℚ) / 2^k) / 2 + 1 / (2^k*2) := by
        rw [add_div, add_div, add_div, div_mul_eq_div_div, div_mul_eq_div_div]
      rw [E]
      linarith

theorem meanVisits_log (t : Tree ℕ) (m : ℕ) (h : size t ≤ m) :
    meanVisits t ≤ (Nat.clog 2 m : ℚ) + 1 := by
  have hp := Nat.le_pow_clog (by decide : 1 < 2) m
  have hc : (size t : ℚ) ≤ (2 : ℚ)^Nat.clog 2 m := by exact_mod_cast h.trans hp
  have hd : (size t : ℚ) / 2 ^ Nat.clog 2 m ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hc)
  linarith [meanVisits_cut t (Nat.clog 2 m)]

def randomTotal : ℕ → Tree ℕ → ℚ
  | 0, _ => 0
  | n+1, t => fairInsertMean t (fun u c => (c : ℚ) + randomTotal n u)

theorem randomTotal_upper (n m : ℕ) (t : Tree ℕ) (h : size t + n ≤ m) :
    randomTotal n t ≤ (n : ℚ) * ((Nat.clog 2 m : ℚ)+1) := by
  induction n generalizing t with
  | zero => simp [randomTotal]
  | succ n ih =>
    rw [randomTotal]
    let B : ℚ := (Nat.clog 2 m : ℚ)+1
    have a := mean_mono t (fun u c => (c : ℚ) + randomTotal n u)
      (fun _ c => (c : ℚ) + (n : ℚ)*B) (fun u c hu => add_le_add_left (ih u (by omega)) _)
    rw [mean_shift] at a
    have b : meanVisits t ≤ B := meanVisits_log t m (by omega)
    change fairInsertMean _ _ ≤ meanVisits t + (n : ℚ) * B at a
    simp only [Nat.cast_succ]
    change _ ≤ (↑n + 1) * B
    linarith

theorem random_empty_upper (n : ℕ) :
    randomTotal n .empty ≤ (n : ℚ) * ((Nat.clog 2 n : ℚ)+1) :=
  randomTotal_upper n n .empty (by simp [size])

theorem fairInsert_support_mono (t : Tree ℕ) (f g : Tree ℕ → ℕ → ℚ)
    (h : ∀ u c, size u = size t + 1 → pathLength u = pathLength t + c → f u c ≤ g u c) :
    fairInsertMean t f ≤ fairInsertMean t g := by
  induction t generalizing f g with
  | empty => exact h _ _ rfl rfl
  | node l x r il ir =>
    rw [fairInsertMean, fairInsertMean]
    have hl := il (fun l' c => f (.node l' 0 r) (c+1))
      (fun l' c => g (.node l' 0 r) (c+1))
      (fun u c hu up => h _ _ (by simp [size,hu]; omega)
        (by simp [pathLength, up, size, hu]; omega))
    have hr := ir (fun r' c => f (.node l 0 r') (c+1))
      (fun r' c => g (.node l 0 r') (c+1))
      (fun u c hu up => h _ _ (by simp [size,hu]; omega)
        (by simp [pathLength, up, size, hu]; omega))
    linarith

theorem fairInsert_const (t : Tree ℕ) (d : ℚ) :
    fairInsertMean t (fun _ _ => d) = d := by
  induction t with
  | empty => rfl
  | node l x r il ir => rw [fairInsertMean, il, ir]; ring

/-- All coin outcomes obey the same information-free depth lower bound. -/
theorem randomTotal_lower (n : ℕ) (t : Tree ℕ) (k : ℕ) :
    ((k * (size t + n - (2^k-1)) : ℕ) : ℚ) ≤ pathLength t + randomTotal n t := by
  induction n generalizing t with
  | zero =>
    simp only [randomTotal, Nat.add_zero, add_zero]
    have dl := depth_lower t k
    have sb := shallow_bound t k
    by_cases q : 2^k-1 ≤ size t
    · have h : k * shallow t k ≤ k * (2^k-1) := Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast (show k * (size t - (2^k-1)) ≤ pathLength t by
        rw [Nat.mul_sub_left_distrib]; omega)
    · rw [Nat.sub_eq_zero_of_le (by omega : size t ≤ 2^k-1)]
      positivity
  | succ n ih =>
    let B : ℚ := ((k * (size t + (n+1) - (2^k-1)) : ℕ) : ℚ)
    have h := fairInsert_support_mono t (fun _ _ => B)
      (fun u c => (c : ℚ) + randomTotal n u + pathLength t) (fun u c hu hp => by
        have h := ih u
        rw [hu, hp, Nat.cast_add] at h
        have he : size t+1+n = size t+(n+1) := by omega
        rw [he] at h
        change B ≤ _ at h
        change B ≤ (c : ℚ) + randomTotal n u + pathLength t
        linarith)
    rw [fairInsert_const, mean_shift] at h
    change B ≤ _
    rw [randomTotal, add_comm]
    exact h

theorem random_empty_lower (n : ℕ) :
    ((Nat.log 2 (n/2) * (n/2) : ℕ) : ℚ) ≤ randomTotal n .empty := by
  by_cases hn : n/2 = 0
  · have h := randomTotal_lower n (.empty : Tree ℕ) 0
    simpa [hn,size,pathLength] using h
  · let k := Nat.log 2 (n/2)
    have h := randomTotal_lower n (.empty : Tree ℕ) k
    simp only [size, Nat.zero_add, pathLength, Nat.cast_zero, zero_add] at h
    have hp : 2^k ≤ n/2 := Nat.pow_log_le_self _ hn
    have q : k*(n/2) ≤ k*(n-(2^k-1)) := Nat.mul_le_mul_left _ (by omega)
    exact (by exact_mod_cast q : ((k*(n/2) : ℕ) : ℚ) ≤ ((k*(n-(2^k-1)) : ℕ) : ℚ)).trans h

/-- An outcome list drives one insertion. If the tape is exhausted it
continues to the right, which also realizes the all-right worst outcome. -/
def coinInsert : Tree ℕ → List Bool → Tree ℕ × ℕ
  | .empty, _ => (.node .empty 0 .empty,0)
  | .node l _ r, true :: bits =>
    let q := coinInsert l bits
    (.node q.1 0 r,q.2+1)
  | .node l _ r, tape =>
    let q := coinInsert r tape.tail
    (.node l 0 q.1,q.2+1)

theorem coinInsert_size_cost (t : Tree ℕ) (bits : List Bool) :
    size (coinInsert t bits).1 = size t + 1 ∧ (coinInsert t bits).2 ≤ size t := by
  induction t generalizing bits with
  | empty => simp [coinInsert,size]
  | node l x r il ir =>
    cases bits with
    | nil =>
      have h := ir []
      simp [coinInsert,size,h.1]
      omega
    | cons b bits =>
      cases b
      · have h := ir bits
        simp [coinInsert,size,h.1]
        omega
      · have h := il bits
        simp [coinInsert,size,h.1]
        omega

theorem coinInsert_rightChain (n : ℕ) (bits : List Bool) (allRight : ∀ b ∈ bits, b = false) :
    coinInsert (rightChain n) bits = (rightChain (n+1),n) := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    cases bits with
    | nil => simp [rightChain, coinInsert, ih []]
    | cons b bits =>
      have h : b = false := allRight b (by simp)
      subst b
      simp [rightChain, coinInsert, ih bits (fun z hz => allRight z (by simp [hz]))]

def coinBuild : List (List Bool) → Tree ℕ → Tree ℕ × ℕ
  | [], t => (t,0)
  | bits :: batches, t =>
    let first := coinInsert t bits
    let later := coinBuild batches first.1
    (later.1,first.2 + later.2)

theorem coinBuild_worst_bound (batches : List (List Bool)) (t : Tree ℕ) :
    2 * (coinBuild batches t).2 + batches.length ≤
      batches.length * (2 * size t + batches.length) := by
  induction batches generalizing t with
  | nil => simp [coinBuild]
  | cons bits batches ih =>
    have h := coinInsert_size_cost t bits
    have q := ih (coinInsert t bits).1
    rw [h.1] at q
    simp only [coinBuild, List.length_cons]
    nlinarith [h.2]

theorem coinBuild_rightChain (batches : List (List Bool)) (n : ℕ)
    (allRight : ∀ bits ∈ batches, ∀ b ∈ bits, b = false) :
    (coinBuild batches (rightChain n)).1 = rightChain (n+batches.length) ∧
    2 * (coinBuild batches (rightChain n)).2 + batches.length =
      batches.length * (2*n+batches.length) := by
  induction batches generalizing n with
  | nil => simp [coinBuild]
  | cons bits batches ih =>
    have q := coinInsert_rightChain n bits (allRight bits (by simp))
    have h := ih (n+1) (fun bs hb => allRight bs (by simp [hb]))
    simp only [coinBuild,q,List.length_cons]
    exact ⟨by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h.1, by nlinarith [h.2]⟩

end CLRS.SearchTrees.EqualKeys
