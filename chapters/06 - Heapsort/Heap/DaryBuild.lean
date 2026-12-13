import Heap.DaryDown
import Heap.Build
import Mathlib.Algebra.BigOperators.Intervals

/-! Building by insertion, with one swap charged each time a key
moves a level toward the root. -/
namespace CLRS.Heap.Dary
open Finset
variable {α : Type*} [LinearOrder α]

/-- Insert the successive entries of the original array. Positions past
the end of the current heap have no effect on a sift. -/
def buildBy (d : ℕ) (A : ℕ → α) : ℕ → (ℕ → α) × ℕ
  | 0 => (A,0)
  | n+1 =>
    let r := buildBy d A n
    let s := insert d n r.1 (A n)
    (s.1,r.2+s.2)

theorem buildBy_correct (d : ℕ) (A : ℕ → α) (n : ℕ) :
    IsHeap d n (buildBy d A n).1 := by
  induction n with
  | zero => intro i _ h; omega
  | succ n ih => exact insert_correct ih (A n)

def pathSum (d n : ℕ) : ℕ := ∑ i ∈ range n, depth d i

theorem buildBy_upper (d : ℕ) (A : ℕ → α) (n : ℕ) :
    (buildBy d A n).2 ≤ pathSum d n := by
  induction n with
  | zero => simp [buildBy,pathSum]
  | succ n ih =>
    rw [pathSum,sum_range_succ]
    exact Nat.add_le_add ih (up_bound d _ n)

/-- A unique maximum travels all the way to the root, leaving all the
active keys bounded by the maximum. -/
theorem up_maximum {d n i : ℕ} {A : ℕ → α} (hin : i < n)
    (hm : ∀ j < n, j ≠ i → A j < A i) :
    (up d A i).2 = depth d i ∧ ∀ j < n, (up d A i).1 j ≤ A i := by
  induction i using Nat.strong_induction_on generalizing A with
  | h i ih =>
    rw [up,depth]
    by_cases hi : 0 < i
    · simp only [dif_pos hi]
      let p := parent d i
      have hp : p < i := parent_lt hi
      have h := hm p (hp.trans hin) hp.ne
      rw [show (if A (parent d i) < A i then (let r := up d (swap A i (parent d i)) (parent d i); (r.1,r.2+1)) else (A,0)) = _ from if_pos h]
      have hmax : ∀ j < n, j ≠ p → swap A i p j < swap A i p p := by
        intro j hj hjp
        by_cases hji : j = i
        · subst j; simpa [swap,hp.ne] using h
        · simpa [swap,hp.ne,hji,hjp] using hm j hj hji
      obtain ⟨hl,hu⟩ := ih p hp (hp.trans hin) hmax
      constructor
      · change (up d (swap A i p) p).2 + 1 = 1 + depth d p
        omega
      · simpa [swap,hp.ne] using hu
    · simp only [dif_neg hi]
      refine ⟨trivial,fun j hj => ?_⟩
      by_cases e : j = i
      · subst j; exact le_rfl
      · exact (hm j hj e).le

theorem buildBy_increasing (d n : ℕ) :
    (buildBy d id n).2 = pathSum d n ∧ ∀ j < n, (buildBy d id n).1 j < n := by
  induction n with
  | zero => simp [buildBy,pathSum]
  | succ n ih =>
    rcases ih with ⟨hcost,hkeys⟩
    let A : ℕ → ℕ := Function.update (buildBy d id n).1 n n
    have hm : ∀ j < n+1, j ≠ n → A j < A n := by
      intro j hj hjn
      simpa [A,Function.update_of_ne hjn] using hkeys j (by omega)
    obtain ⟨he,hk⟩ := up_maximum (d:=d) (Nat.lt_succ_self n) hm
    constructor
    · rw [pathSum,sum_range_succ]
      change (buildBy d id n).2 + (up d A n).2 = _
      rw [hcost,he]; rfl
    · intro j hj
      change (up d A n).1 j < n+1
      have h := hk j hj
      have ha : A n = n := by simp [A]
      omega

/-- Exact attained worst-case number of swaps in BUILD-MAX-HEAP′. -/
theorem buildBy_worst (d n : ℕ) :
    IsGreatest (Set.range fun A : ℕ → ℕ => (buildBy d A n).2) (pathSum d n) :=
  ⟨⟨id,(buildBy_increasing d n).1⟩,by rintro _ ⟨A,rfl⟩; exact buildBy_upper d A n⟩

theorem binary_depth (i : ℕ) : depth 2 i = Nat.log 2 (i+1) := by
  simpa using depth_log (d:=2) (by decide) i

theorem pathSum_upper (n : ℕ) : pathSum 2 n ≤ n * Nat.log 2 n := by
  unfold pathSum
  rw [show n * Nat.log 2 n = ∑ _i ∈ range n, Nat.log 2 n by simp]
  apply sum_le_sum
  intro i hi
  rw [binary_depth]
  exact Nat.log_mono_right (by have := mem_range.mp hi; omega)

theorem pathSum_lower (n : ℕ) : (n-n/2) * (Nat.log 2 n-1) ≤ pathSum 2 n := by
  calc
    _ = ∑ _i ∈ Ico (n/2) n, (Nat.log 2 n-1) := by simp [Nat.card_Ico]
    _ ≤ ∑ i ∈ Ico (n/2) n, depth 2 i := by
      apply sum_le_sum
      intro i hi
      rw [binary_depth, ← Nat.log_div_base]
      exact Nat.log_mono_right ((mem_Ico.mp hi).1.trans (Nat.le_succ _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (by intros; omega)

/-- The two build algorithms return different valid heaps on [0,1,2].
Compare position 1 in the zero-based representation with position 2
in the one-based representation. -/
theorem different_builds :
    (buildBy 2 (id : ℕ → ℕ) 3).1 1 = 0 ∧ Build.build 3 (fun i => i-1) 2 = 1 := by
  constructor
  · rw [buildBy, insert, up]
    simp [parent,buildBy,insert,up,swap]
  · simp [Build.build,Build.buildLoop,Build.heapify,Build.sift,Build.winner,Build.larger,Build.swap]; decide

/-- At every n ≥ 4, explicit constant-factor bounds for the worst-case
swap count. The O(n) loop and final comparisons do not change the order. -/
theorem binary_worst_bounds {n : ℕ} (hn : 4 ≤ n) :
    n * Nat.log 2 n ≤ 4 * pathSum 2 n ∧ pathSum 2 n ≤ n * Nat.log 2 n := by
  refine ⟨?_,pathSum_upper n⟩
  have hl : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by exact hn)
  have he : n ≤ 2*(n-n/2) := by omega
  have he' : Nat.log 2 n ≤ 2*(Nat.log 2 n-1) := by omega
  calc
    _ ≤ (2*(n-n/2)) * (2*(Nat.log 2 n-1)) := Nat.mul_le_mul he he'
    _ = 4*((n-n/2)*(Nat.log 2 n-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (pathSum_lower n)

theorem one_based_iff (n : ℕ) (A : ℕ → α) :
    IsHeap 2 n (fun i => A (i+1)) ↔ Build.HeapFrom A n 1 := by
  constructor
  · intro h j hj _ _ c hc hcn
    rcases hc with rfl|rfl
    · have h₀ := h (2*j-1) (by omega) (by omega)
      dsimp only at h₀
      have hp : parent 2 (2*j-1) + 1 = j := by unfold parent; omega
      rwa [hp,show 2*j-1+1 = 2*j by omega] at h₀
    · have h₀ := h (2*j) (by omega) (by omega)
      have hp : parent 2 (2*j) + 1 = j := by unfold parent; omega
      dsimp only at h₀
      rwa [hp] at h₀
  · intro h i hi hn
    have hc : Build.Child (parent 2 i + 1) (i+1) := by
      unfold Build.Child parent
      omega
    exact h _ (by omega) (by omega) (by obtain h := parent_lt (d:=2) hi; omega) _ hc (by omega)

end CLRS.Heap.Dary
