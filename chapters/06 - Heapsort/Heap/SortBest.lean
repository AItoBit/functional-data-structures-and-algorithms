import Heap.SortMarks
import Heap.LargeLeaves
import Heap.Threshold

/-! # Lower bound for every distinct-key heap -/

namespace CLRS.Heap.Sort
open Finset
variable {α : Type*} [LinearOrder α]

def marked (t : α) (n : ℕ) (A : Arr α) :=
  (Icc 1 n).filter fun j => t ≤ A j

@[simp] theorem mem_marked {t : α} {n i : ℕ} {A : Arr α} :
    i ∈ marked t n A ↔ 1 ≤ i ∧ i ≤ n ∧ t ≤ A i := by
  simp [marked,and_assoc]

theorem marked_perm {t : α} {n : ℕ} {A B : Arr α} (h : Permutes n A B) :
    (marked t n A).card = (marked t n B).card := by
  obtain ⟨σ,e,p⟩ := h
  symm
  apply card_equiv σ
  intro i
  simp only [mem_marked,e]
  constructor
  · intro ⟨a,b,c⟩
    exact ⟨index_pos p a,index_le p b,c⟩
  · intro ⟨a,b,c⟩
    have low : 1 ≤ i := by
      by_contra! h
      rw [p i (Or.inr (by omega))] at a
      omega
    have high : i ≤ n := by
      by_contra! h
      rw [p i (Or.inl h)] at b
      omega
    exact ⟨low,high,c⟩

theorem marked_step_subset {t : α} {n : ℕ} {A : Arr α} (h : HeapFrom A (n+1) 1) :
    marked t n (step n A).1 ⊆ marked t (n+1) A := by
  intro i hi
  obtain ⟨a,b,c⟩ := mem_marked.mp hi
  exact mem_marked.mpr ⟨a,by omega,step_contained h i a b c⟩

theorem marked_step_card {t : α} {n : ℕ} {A : Arr α} (hb : t ≤ A 1) :
    (marked t n (step n A).1).card + 1 = (marked t (n+1) A).card := by
  have hrep : Permutes n (exchange (n+1) A) (step n A).1 := Build.heapify_perm n 1 _
  have hp := marked_perm (t:=t) ((exchange_perm A (show 1 ≤ n+1 by omega)).trans
    (hrep.mono (show n ≤ n+1 by omega)))
  have ht : (step n A).1 (n+1) = A 1 := by
    obtain ⟨σ,e,p⟩ := Build.heapify_perm n 1 (exchange (n+1) A)
    change Build.heapify n 1 (exchange (n+1) A) (n+1) = _
    rw [e,p _ (Or.inl (by omega)),exchange,Equiv.swap_apply_right]
  have z : marked t (n+1) (step n A).1 = insert (n+1) (marked t n (step n A).1) := by
    ext j
    simp only [mem_marked,mem_insert]
    by_cases hj : j = n+1
    · subst j; simp [ht,hb]
    · simp [hj]; omega
  rw [z,card_insert_of_not_mem (by simp)] at hp
  exact hp.symm

/-- Distinct witness positions for each small replacement and distinct
initially marked tail indices for the other replacements. -/
theorem witnesses {t : α} {b n : ℕ} {A : Arr α}
    (hb : 1 ≤ b) (hbn : b ≤ n) (h : HeapFrom A n 1)
    (cnt : (marked t n A).card = n-b) :
    ∃ lost tail : Finset ℕ,
      lost ⊆ marked t n A ∧ tail ⊆ (marked t n A).filter (fun j => b < j) ∧
      lost.card + tail.card = n-b ∧ (∑ j ∈ lost, Nat.log 2 j) ≤ (loop n A).2 := by
  by_cases e : n = b
  · subst n
    exact ⟨∅,∅,empty_subset _,empty_subset _,by simp,by simp⟩
  have hh : 2 ≤ n := by omega
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  let B := (step (k+1) A).1
  have root : t ≤ A 1 := by
    have nonempty : (marked t (k+2) A).Nonempty := card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := nonempty
    obtain ⟨a,c,d⟩ := mem_marked.mp hj
    exact d.trans (root_max h a c)
  have size := marked_step_card (n:=k+1) root
  change (marked t (k+1) B).card + 1 = (marked t (k+2) A).card at size
  have cntB : (marked t (k+1) B).card = k+1-b := by
    omega
  have heapB : HeapFrom B (k+1) 1 := Build.heapify_correct le_rfl (exchange_prefix h)
  obtain ⟨lost,tail,hl,ht,hcard,hcost⟩ := witnesses hb (by omega) heapB cntB
  have sub : marked t (k+1) B ⊆ marked t (k+2) A := marked_step_subset h
  have htail : tail ⊆ (marked t (k+2) A).filter (fun j => b < j) := by
    intro j hj
    obtain ⟨a,d⟩ := mem_filter.mp (ht hj)
    exact mem_filter.mpr ⟨sub a,d⟩
  by_cases high : t ≤ A (k+2)
  · have nt : k+2 ∉ tail := fun m => by have g := mem_marked.mp (mem_filter.mp (ht m)).1; omega
    refine ⟨lost,insert (k+2) tail,hl.trans sub,?_,?_,?_⟩
    · exact insert_subset (mem_filter.mpr ⟨mem_marked.mpr ⟨by omega,le_rfl,high⟩,by omega⟩) htail
    · rw [card_insert_of_not_mem nt]; omega
    · rw [loop]; change _ ≤ (loop (k+1) B).2 + _ + 1; omega
  obtain ⟨j,a,c,d,f,g⟩ := step_loses_mark (show 1 ≤ k+1 by omega) h root (lt_of_not_ge high)
  have nl : j ∉ lost := fun m => not_le_of_gt f (mem_marked.mp (hl m)).2.2
  have gj : Nat.log 2 j ≤ (step (k+1) A).2 :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega : j < 2 ^ ((step (k+1) A).2+1)))
  refine ⟨insert j lost,tail,insert_subset (mem_marked.mpr ⟨a,by omega,d⟩) (hl.trans sub),htail,?_,?_⟩
  · rw [card_insert_of_not_mem nl]; omega
  · rw [sum_insert nl,loop]
    change _ ≤ (loop (k+1) B).2 + _ + 1
    omega
termination_by n
decreasing_by omega

theorem best_case_marked {t : α} {n : ℕ} {A : Arr α} (hn : 512 ≤ n)
    (h : HeapFrom A n 1) (cnt : (marked t n A).card = n-n/2) :
    n * Nat.log 2 n ≤ 32 * (loop n A).2 := by
  obtain ⟨lost,tail,_,ht,hcard,hcost⟩ := witnesses (b:=n/2) (by omega) (by omega) h cnt
  have bound : 3 * ((marked t n A).filter (fun j => n/2 < j)).card ≤ 2*(marked t n A).card := by
    apply Geometry.large_leaves _ (fun j hj => ⟨(mem_marked.mp hj).1,(mem_marked.mp hj).2.1⟩) _ (by omega)
    intro j hj hj₂
    obtain ⟨a,c,d⟩ := mem_marked.mp hj
    have hp : 1 ≤ j/2 := by omega
    have hc : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
    unfold Geometry.parent
    exact mem_marked.mpr ⟨hp,by omega,d.trans (h _ hp hp (by omega) j hc c)⟩
  have hc := card_le_card ht
  have many : n ≤ 8*lost.card := by omega
  exact (Geometry.removed_depth_budget hn lost many).trans (Nat.mul_le_mul_left _ hcost)

/-- For distinct keys every input order incurs logarithmic average repair work. -/
theorem best_case_distinct {n : ℕ} {A : Arr α} (hn : 512 ≤ n)
    (inj : Set.InjOn A (Set.Icc 1 n)) :
    n * Nat.log 2 n ≤ 32 * (loop n (Build.build n A)).2 := by
  obtain ⟨t,ht⟩ := Geometry.threshold_exists A (k:=n-n/2) (by omega) (by omega) inj
  have hc := marked_perm (t:=t) (show Permutes n A (Build.build n A) from Build.build_perm n A)
  exact best_case_marked hn (Build.build_correct n A) (hc.symm.trans ht)

theorem increasing_case {n : ℕ} {A : Arr α} (hn : 512 ≤ n)
    (h : StrictMonoOn A (Set.Icc 1 n)) :
    n * Nat.log 2 n ≤ 32 * (loop n (Build.build n A)).2 :=
  best_case_distinct hn h.injOn

theorem decreasing_case {n : ℕ} {A : Arr α} (hn : 512 ≤ n)
    (h : StrictAntiOn A (Set.Icc 1 n)) :
    n * Nat.log 2 n ≤ 32 * (loop n (Build.build n A)).2 :=
  best_case_distinct hn h.injOn

end CLRS.Heap.Sort
