import Heap.Queue
import Heap.BuildCosts

/-! # Extraction, deletion and reversed priorities -/
namespace CLRS.Heap.Queue
open Build
variable {α : Type*} [LinearOrder α]

theorem child_div {j c : ℕ} (h : Child j c) : c/2 = j := by
  rcases h with e|e <;> omega

theorem child_parent (c : ℕ) : Child (c/2) c := by
  unfold Child
  omega

theorem heap_iff {A : ℕ → α} {n : ℕ} : IsHeap A n ↔ HeapFrom A n 1 := by
  constructor
  · intro H j hj _ _ c hc cn
    have d := child_div hc
    exact d ▸ (H c (by omega) cn (by omega))
  · intro H j hj jn _
    exact H (j/2) (by omega) (by omega) (by omega) j (child_parent j) jn

theorem shrink {A : ℕ → α} {n m : ℕ} (H : IsHeap A n) (h : m ≤ n) : IsHeap A m :=
  fun j hj hm h0 => H j hj (hm.trans h) h0

def delete (A : ℕ → α) (n i : ℕ) : ℕ → α :=
  if i = n then A
  else if A i ≤ A n then rise A i (A n)
  else heapify (n-1) i (put A i (A n))

theorem delete_correct {A : ℕ → α} {n i : ℕ} (H : IsHeap A n)
    (hi : 0 < i) (_hn : i ≤ n) : IsHeap (delete A n i) (n-1) := by
  have H' := shrink H (Nat.sub_le n 1)
  unfold delete
  split_ifs with e h
  · exact H'
  · exact rise_heap (raise_hole H' hi h)
  · apply heap_iff.mpr
    apply heapify_repair
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro j c hj hc cn ne
      have d := child_div hc
      have q : 1 < c := by omega
      by_cases eq : c = i
      · subst c
        simpa [put,ne] using (le_of_not_ge h).trans (d ▸ H' i q cn hi.ne')
      · simpa [put,eq,ne] using (d ▸ H' c q cn (by omega))
    · intro p c hp hpi hic cn
      have a := child_div hpi
      have b := child_div hic
      have cp : c ≠ i := by omega
      have pp : p ≠ i := by omega
      have h₁ : A c ≤ A i := by simpa [b] using H' c (by omega) cn (by omega)
      have h₂ : A i ≤ A p := by simpa [a] using H' i (by omega) (by omega) hi.ne'
      simpa [put,cp,pp] using h₁.trans h₂

def extract (A : ℕ → α) (n : ℕ) : Option (α × (ℕ → α)) :=
  if n = 0 then none else some (A 1,heapify (n-1) 1 (put A 1 (A n)))

theorem extract_correct {A : ℕ → α} {n : ℕ} (H : IsHeap A n) (hn : 0 < n) :
    ∃ B, extract A n = some (A 1,B) ∧ IsHeap B (n-1) ∧
      ∀ j, 1 ≤ j → j ≤ n → A j ≤ A 1 := by
  refine ⟨_, if_neg hn.ne', ?_, fun j h jn => root_max H j h jn⟩
  apply heap_iff.mpr
  apply heapify_correct (by decide)
  intro j hj _ _ c hc cn
  have d := child_div hc
  have jc : 1 < c := by omega
  simpa [put,show j ≠ 1 by omega,show c ≠ 1 by omega,d] using
    H c jc (by omega) (by omega)

def minimum (A : ℕ → α) (n : ℕ) : Option α := @maximum (OrderDual α) A n
def extractMin (A : ℕ → α) (n : ℕ) : Option (α × (ℕ → α)) := @extract (OrderDual α) (OrderDual.instLinearOrder α) A n
def decrease (A : ℕ → α) (n i : ℕ) (x : α) : Option (ℕ → α) := @increase (OrderDual α) (OrderDual.instLinearOrder α) A n i x
def insertMin (A : ℕ → α) (n : ℕ) (x : α) : ℕ → α := @insert (OrderDual α) (OrderDual.instLinearOrder α) A n x

/-- A new leaf starts with a bottom key so increase-key's guard succeeds.
Directly leaving a hole implements the same upward move. -/
theorem insert_from_bottom {A : ℕ → α} {n : ℕ} {bot x : α} (hb : bot ≤ x) :
    increase (put A (n+1) bot) (n+1) (n+1) x =
      some (rise (put A (n+1) bot) (n+1) x) := by
  simp [increase,put,hb]

theorem rise_perm (A : ℕ → α) (n i : ℕ) (x : α) (hi : i ≤ n) :
    ∃ σ : Equiv.Perm ℕ, (∀ j, rise A i x j = put A i x (σ j)) ∧
        ∀ j, n < j ∨ j = 0 → σ j = j := by
  rw [rise]
  split
  · next h =>
    obtain ⟨σ,e,f⟩ := rise_perm (put A i (A (i/2))) n (i/2) x (by omega)
    have d : i/2 ≠ i := by omega
    refine ⟨σ.trans (Equiv.swap i (i/2)),fun j => (e j).trans ?_, ?_⟩
    · change put (put A i (A (i/2))) (i/2) x (σ j) =
        put A i x (Equiv.swap i (i/2) (σ j))
      by_cases a : σ j = i
      · simp [a,put,d,d.symm]
      by_cases b : σ j = i/2
      · simp [b,put,d,d.symm]
      simp [put,a,b,Equiv.swap_apply_of_ne_of_ne a b]
    · intro j hj
      change Equiv.swap i (i/2) (σ j) = j
      rw [f j hj,Equiv.swap_apply_of_ne_of_ne] <;> omega
  · exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
termination_by i
decreasing_by omega

theorem extract_perm (A : ℕ → α) (n : ℕ) (hn : 0 < n) :
    ∃ B, extract A n = some (A 1,B) ∧
      ∃ σ : Equiv.Perm ℕ, σ n = 1 ∧
        (∀ j, 1 ≤ j → j < n → B j = A (σ j)) ∧
        ∀ j, n < j ∨ j = 0 → σ j = j := by
  have nh : ¬ n = 0 := hn.ne'
  refine ⟨_,if_neg nh,?_⟩
  obtain ⟨σ,e,f⟩ := heapify_perm (n-1) 1 (put A 1 (A n))
  refine ⟨σ.trans (Equiv.swap 1 n), ?_, ?_, ?_⟩
  · change Equiv.swap 1 n (σ n) = 1
    rw [f n (by omega), Equiv.swap_apply_right]
  · intro j hj jn
    rw [e]
    change put A 1 (A n) (σ j) = A (Equiv.swap 1 n (σ j))
    by_cases h : σ j = 1
    · simp [h,put]
    have hn' : σ j ≠ n := by
      intro q
      have z := σ.injective (q.trans (f n (by omega)).symm)
      omega
    simp [put,h,Equiv.swap_apply_of_ne_of_ne h hn']
  · intro j hj
    change Equiv.swap 1 n (σ j) = j
    rw [f j (by omega),Equiv.swap_apply_of_ne_of_ne] <;> omega

def siftFuel (n : ℕ) : ℕ → ℕ → (ℕ → α) → ℕ → α
  | 0,_,A => A
  | f+1,i,A =>
    let t := winner n A i
    if 0 < i ∧ i < t ∧ t ≤ n then
      siftFuel n f t (swap A i t)
    else A

theorem siftFuel_eq (n f i : ℕ) (A : ℕ → α) (h : n+1-i ≤ f) :
    siftFuel n f i A = heapify n i A := by
  induction f generalizing i A with
  | zero =>
    rw [heapify,sift]
    split
    · omega
    · rfl
  | succ f ih =>
    rw [heapify,sift]
    unfold siftFuel
    dsimp only
    split_ifs with h'
    · exact ih _ _ (by omega)
    · rfl

theorem extract_example :
    let A : ℕ → ℕ := fun i => [15,13,9,5,12,8,7,4,0,6,2,1][i-1]?.getD 0
    (extract A 12).map (fun (x,B) => (x,(List.range 11).map fun i => B (i+1))) =
      some (15,[13,12,9,5,6,8,7,4,0,1,2]) := by
  simp only [extract,show (12:ℕ) ≠ 0 by decide,if_false,Option.map_some,
    ← siftFuel_eq 11 11 1 _ (by decide : 11+1-1 ≤ 11)]
  decide

theorem delete_perm (A : ℕ → α) (n i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    ∃ σ : Equiv.Perm ℕ, σ n = i ∧
      (∀ j, 1 ≤ j → j < n → delete A n i j = A (σ j)) ∧
      ∀ j, n < j ∨ j = 0 → σ j = j := by
  by_cases h : i = n
  · subst i
    exact ⟨Equiv.refl _,rfl,fun _ _ _ => by simp [delete],fun _ _ => rfl⟩
  have hn : i ≤ n-1 := by omega
  have p : ∃ τ : Equiv.Perm ℕ,
      (∀ j, delete A n i j = put A i (A n) (τ j)) ∧
      ∀ j, n-1 < j ∨ j = 0 → τ j = j := by
    unfold delete
    rw [if_neg h]
    split
    · exact rise_perm A (n-1) i (A n) hn
    · exact heapify_perm (n-1) i (put A i (A n))
  obtain ⟨τ,e,f⟩ := p
  refine ⟨τ.trans (Equiv.swap i n), ?_, ?_, ?_⟩
  · change Equiv.swap i n (τ n) = i
    rw [f n (by omega),Equiv.swap_apply_right]
  · intro j hj jn
    rw [e]
    change put A i (A n) (τ j) = A (Equiv.swap i n (τ j))
    by_cases q : τ j = i
    · simp [q,put]
    have hn' : τ j ≠ n := by
      intro q
      have z := τ.injective (q.trans (f n (by omega)).symm)
      omega
    simp [put,q,Equiv.swap_apply_of_ne_of_ne q hn']
  · intro j hj
    change Equiv.swap i n (τ j) = j
    rw [f j (by omega), Equiv.swap_apply_of_ne_of_ne] <;> omega

/-- Figure 6.5. The update moves upward from slot nine to slot two. -/
theorem increase_example :
    let A : ℕ → ℕ := fun i =>
      [16,14,10,8,7,9,3,2,4,1][i-1]?.getD 0
    (increase A 10 9 15).map (fun B => (List.range 10).map fun i => B (i+1)) =
      some [16,15,10,14,7,9,3,2,8,1] := by
  simp only [increase,show 0 < (9:ℕ) ∧ (9:ℕ) ≤ 10 ∧
    (4:ℕ) ≤ 15 by decide,if_true,Option.map_some,
    ← riseFuel_eq 9 _ 9 _ (by decide : 9 ≤ 9)]
  decide

end CLRS.Heap.Queue

namespace CLRS.Heap.Queue
open Build
variable {α : Type*} [LinearOrder α]

/-- The exchange-based loop for comparison with the hole implementation. -/
def riseSwap (A : ℕ → α) (i : ℕ) : ℕ → α :=
  if h : 1 < i ∧ A (i/2) < A i then riseSwap (swap A i (i/2)) (i/2)
  else A
termination_by i
decreasing_by omega

theorem rise_eq_swaps (A : ℕ → α) (i : ℕ) (x : α) :
    rise A i x = riseSwap (put A i x) i := by
  rw [rise,riseSwap]
  by_cases h : 1 < i ∧ A (i/2) < x
  · have ne : i/2 ≠ i := by omega
    have hh : 1 < i ∧ put A i x (i/2) < put A i x i := by simpa [put,ne] using h
    rw [dif_pos h,dif_pos hh,rise_eq_swaps]
    apply congrArg (fun B => riseSwap B (i/2))
    funext j
    by_cases q : j = i
    · simp [q,put,swap,ne,ne.symm]
    by_cases p : j = i/2
    · simp [p,put,swap,ne]
    simp [q,p,put,swap,Equiv.swap_apply_of_ne_of_ne q p]
  · have hh : ¬ (1 < i ∧ put A i x (i/2) < put A i x i) := by
      intro e
      have ne : i/2 ≠ i := by omega
      exact h (by simpa [put,ne] using e)
    rw [dif_neg h,dif_neg hh]
termination_by i
decreasing_by omega

/-- The hole loop writes one array position per iteration, then fills the
final hole. Tests and scalar updates are charged separately. -/
def riseWrites (A : ℕ → α) (i : ℕ) (x : α) : ℕ := riseCount A i x + 1

theorem riseWrites_bound (A : ℕ → α) (i : ℕ) (x : α) :
    riseWrites A i x ≤ Nat.log 2 i + 1 :=
  Nat.add_le_add_right (riseCount_bound A i x) _

theorem rise_overwrite (A : ℕ → α) (i : ℕ) (bot x : α) :
    rise (put A i bot) i x = rise A i x := by
  rw [rise.eq_1 (put A i bot) i x, rise.eq_1 A i x]
  by_cases h : 1 < i ∧ A (i/2) < x
  · have ne : i/2 ≠ i := by omega
    have hh : 1 < i ∧ put A i bot (i/2) < x := by simpa [put,ne] using h
    rw [dif_pos hh,dif_pos h]
    apply congrArg (fun B => rise B (i/2) x)
    funext j
    by_cases q : j = i <;> simp [put,q,ne]
  · have hh : ¬ (1 < i ∧ put A i bot (i/2) < x) := by
      intro e
      have ne : i/2 ≠ i := by omega
      exact h (by simpa [put,ne] using e)
    rw [dif_neg hh,dif_neg h]
    funext j
    by_cases q : j = i <;> simp [put,q]

theorem insert_sentinel {A : ℕ → α} {n : ℕ} {bot x : α} (hb : bot ≤ x) :
    increase (put A (n+1) bot) (n+1) (n+1) x = some (insert A n x) := by
  rw [insert_from_bottom hb,rise_overwrite,insert]

def IsMinHeap (A : ℕ → α) (n : ℕ) : Prop := @IsHeap (OrderDual α) (OrderDual.instLinearOrder α) A n

theorem min_insert_correct {A : ℕ → α} {n : ℕ} (H : IsMinHeap A n) (x : α) :
    IsMinHeap (insertMin A n x) (n+1) := by
  unfold IsMinHeap insertMin at *
  exact @insert_correct (OrderDual α) (OrderDual.instLinearOrder α) A n H x

theorem min_extract_correct {A : ℕ → α} {n : ℕ} (H : IsMinHeap A n) (h : 0 < n) :
    ∃ B, extractMin A n = some (A 1,B) ∧ IsMinHeap B (n-1) ∧
      ∀ j, 1 ≤ j → j ≤ n → A 1 ≤ A j := by
  unfold IsMinHeap extractMin at *
  exact @extract_correct (OrderDual α) (OrderDual.instLinearOrder α) A n H h

theorem decrease_correct {A B : ℕ → α} {n i : ℕ} {x : α} (H : IsMinHeap A n)
    (h : decrease A n i x = some B) : IsMinHeap B n :=
  @increase_correct (OrderDual α) (OrderDual.instLinearOrder α) A B n i x H h

/-- A downward visit costs at most two key comparisons and one
exchange. An upward visit uses one comparison and at most one write.
These bounds count visits plus constant setup for each operation. -/
def extractVisits (A : ℕ → α) (n : ℕ) : ℕ :=
  (sift (n-1) 1 (put A 1 (A n))).2 + 1

def deleteVisits (A : ℕ → α) (n i : ℕ) : ℕ :=
  if i = n then 1
  else if A i ≤ A n then riseCount A i (A n) + 1
  else (sift (n-1) i (put A i (A n))).2 + 1

theorem extractVisits_bound (A : ℕ → α) (n : ℕ) :
    extractVisits A n ≤ Nat.log 2 n + 1 := by
  have H := Nat.log_mono_right (b := 2) (Nat.sub_le n 1)
  unfold extractVisits
  by_cases hn : 2 ≤ n
  · have K := swaps_height (show 1 ≤ (1:ℕ) by decide) (by omega : 1 ≤ n-1) (put A 1 (A n))
    simp only [Nat.div_one] at K
    omega
  · have hz : n-1 = 0 := by omega
    rw [hz,sift]
    split <;> omega

theorem deleteVisits_bound (A : ℕ → α) {n i : ℕ} (hi : 0 < i) (hn : i ≤ n) :
    deleteVisits A n i ≤ Nat.log 2 n + 1 := by
  unfold deleteVisits
  split_ifs with he h
  · omega
  · exact Nat.add_le_add_right ((riseCount_bound A i (A n)).trans (Nat.log_mono_right hn)) _
  · have h' := swaps_height hi (by omega : i ≤ n-1) (put A i (A n))
    have hh := Nat.div_le_self (n-1) i
    exact Nat.add_le_add_right (h'.trans (Nat.log_mono_right (hh.trans (Nat.sub_le n 1)))) _

end CLRS.Heap.Queue
