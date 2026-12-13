import Heap.BuildCosts

/-! # Examples, loop version, and a worst-case input for sift-down -/
namespace CLRS.Heap.Build
variable {α : Type*} [LinearOrder α]

/-- Min-heapify uses the same comparisons with the order reversed. -/
def minHeapify (n i : ℕ) (A : ℕ → α) := @heapify αᵒᵈ _ n i A

theorem minHeapify_correct {n i : ℕ} {A : ℕ → α} (hi : 1 ≤ i)
    (h : @HeapFrom αᵒᵈ _ A n (i+1)) : @HeapFrom αᵒᵈ _ (minHeapify n i A) n i :=
  @heapify_correct αᵒᵈ _ _ _ _ hi h

theorem minHeapify_height {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (A : ℕ → α) :
    (@sift αᵒᵈ _ n i A).2 ≤ Nat.log 2 (n/i) :=
  @swaps_height αᵒᵈ _ n i hi hn A

/-- Each iteration advances the current position if a swap is needed.
A state that has finished is fixed by all further steps. -/
def iteration (n : ℕ) (s : ℕ × (ℕ → α)) : ℕ × (ℕ → α) :=
  let t := winner n s.2 s.1
  if 0 < s.1 ∧ s.1 < t ∧ t ≤ n then (t,swap s.2 s.1 t) else s

def iterate (n fuel : ℕ) (s : ℕ × (ℕ → α)) : ℕ × (ℕ → α) :=
  (List.replicate fuel ()).foldl (fun s _ => iteration n s) s

theorem iterate_fixed {n : ℕ} {s : ℕ × (ℕ → α)} (h : iteration n s = s) (fuel : ℕ) :
    iterate n fuel s = s := by
  induction fuel with
  | zero => rfl
  | succ k ih => simpa [iterate, List.replicate_succ, h] using ih

theorem iterate_heapify {n i fuel : ℕ} (A : ℕ → α) (h : n+1-i ≤ fuel) :
    (iterate n fuel (i,A)).2 = heapify n i A := by
  rw [heapify,sift]
  split
  · rename_i ht
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [iterate, List.replicate_succ,List.foldl_cons,iteration,if_pos ht]
      exact iterate_heapify _ (by omega)
  · rename_i ht
    rw [iterate_fixed (show iteration n (i,A) = (i,A) by simp [iteration,ht])]
termination_by fuel
decreasing_by omega

def array (A : List ℕ) (i : ℕ) : ℕ := A[i-1]?.getD 0

def entries (A : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map (fun i => A (i+1))

theorem heapify_example :
    entries (heapify 14 3 (array [27,17,3,16,13,10,1,5,7,12,4,8,9,0])) 14 =
      [27,17,10,16,13,9,1,5,7,12,4,8,3,0] := by simp (config := {decide := true}) [entries, build, buildLoop, heapify, sift, winner, larger, swap, Equiv.swap_apply_def, array]

theorem build_example :
    entries (build 9 (array [5,3,17,10,84,19,6,22,9])) 9 =
      [84,22,19,10,3,17,6,5,9] := by simp (config := {decide := true}) [entries, build, buildLoop, heapify, sift, winner, larger, swap, Equiv.swap_apply_def, array]

theorem ascending_fails :
    ¬ HeapFrom (heapify 4 2 (heapify 4 1 (array [1,2,3,4]))) 4 1 := by
  intro h
  have bad := h 1 (by decide) (by decide) (by decide) 2 (Or.inl rfl) (by decide)
  exact (by simp (config := {decide := true}) [heapify, sift, winner, larger, swap, Equiv.swap_apply_def, array] : ¬ heapify 4 2 (heapify 4 1 (array [1,2,3,4])) 2 ≤
    heapify 4 2 (heapify 4 1 (array [1,2,3,4])) 1) bad

def hole (i j : ℕ) : ℕ := if j = i then 0 else 1

theorem hole_ready (n i : ℕ) : HeapFrom (hole i) n (i+1) := by
  intro j hj _ _ c _ _
  unfold hole
  rw [if_neg (by omega : j ≠ i)]
  split <;> decide

private theorem hole_winner {n i : ℕ} (hi : 1 ≤ i) (h : 2*i ≤ n) :
    winner n (hole i) i = 2*i := by
  unfold winner larger
  have a : 2*i ≠ i := by omega
  have b : 2*i+1 ≠ i := by omega
  simp [hole,a,b,h]

private theorem hole_swap {i j : ℕ} (h : i ≠ j) : swap (hole i) i j = hole j := by
  funext k
  by_cases a : k = i
  · subst k; rw [swap_left]; simp [hole,h,h.symm]
  by_cases b : k = j
  · subst k; rw [swap_right]; simp [hole]
  rw [swap_other _ a b]
  simp [hole,a,b]

theorem hole_swaps {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) :
    (sift n i (hole i)).2 = Nat.log 2 (n/i) := by
  apply le_antisymm (swaps_height hi hn _)
  have lower (k : ℕ) (h : 2^k * i ≤ n) : k ≤ (sift n i (hole i)).2 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ,Nat.mul_assoc] at h
      have hh : 2*i ≤ n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)).trans h
      have he := hole_winner hi hh
      rw [sift]
      have ht : 0 < i ∧ i < winner n (hole i) i ∧ winner n (hole i) i ≤ n := by rw [he]; omega
      rw [dif_pos ht,he,hole_swap (by omega : i ≠ 2*i)]
      exact Nat.succ_le_succ (ih (by omega) hh h)
  apply lower
  exact (Nat.le_div_iff_mul_le hi).mp (Nat.pow_log_le_self _ (Nat.div_pos hn hi).ne')

theorem worst_case (n : ℕ) (h : 1 ≤ n) :
    HeapFrom (hole 1) n 2 ∧ (sift n 1 (hole 1)).2 = Nat.log 2 n :=
  ⟨hole_ready n 1, by simpa using hole_swaps (i := 1) (by decide) h⟩


theorem maxHeap_iff {n : ℕ} {A : ℕ → α} :
    Geometry.MaxHeap A n ↔ HeapFrom A n 1 := by
  constructor
  · intro h j hj _ _ c hc hcn
    have e : Geometry.parent c = j := by unfold Geometry.parent Child at *; omega
    rw [← e]
    apply h c (by unfold Child at hc; omega) hcn
  · intro h i hi hn
    have hp : 1 ≤ Geometry.parent i := by unfold Geometry.parent; omega
    apply h _ hp hp (by unfold Geometry.parent; omega) i _ hn
    exact Geometry.parent_cases

theorem minHeap_iff {n : ℕ} {A : ℕ → α} :
    Geometry.MinHeap A n ↔ @HeapFrom αᵒᵈ _ A n 1 :=
  @maxHeap_iff αᵒᵈ _ n A

private theorem descendants_ge {r j : ℕ} (h : Geometry.Descends r j) : r ≤ j := by
  induction h with
  | root => exact le_rfl
  | @step i hn _ ih => unfold Geometry.parent at ih; omega

private theorem descendant_region {r : ℕ} (hr : 1 ≤ r) : Region (Geometry.Descends r) := by
  refine ⟨fun h => hr.trans (descendants_ge h),?_⟩
  intro i c hi hc
  have hp := hr.trans (descendants_ge hi)
  have he : Geometry.parent c = i := by unfold Geometry.parent Child at *; omega
  apply Geometry.Descends.step (by unfold Child at hc; omega)
  rwa [he]

/-- §6.2 requires the child subtrees alone to be heaps. Other branches
of the original tree are unconstrained. -/
theorem local_heapify {n i : ℕ} {A : ℕ → α} (hi : 1 ≤ i)
    (h : ∀ j c, Geometry.Descends i j → j ≠ i → Child j c → c ≤ n → A c ≤ A j) :
    ∀ j c, Geometry.Descends i j → Child j c → c ≤ n →
      heapify n i A c ≤ heapify n i A j := by
  apply heapify_region (descendant_region hi)
  refine ⟨.root, fun j c hj hc hn he => h j c hj he hc hn, ?_⟩
  intro p c hp hc _ _
  have ge := descendants_ge hp
  unfold Child at hc
  omega

theorem outside_region {n i k : ℕ} {P : ℕ → Prop} (region : Region P) {A : ℕ → α}
    (hi : P i) (hk : ¬ P k) : heapify n i A k = A k := by
  rw [heapify,sift]
  split
  · rename_i h
    obtain hc := winner_side n A i
    rcases hc with e|e
    · omega
    have ht := region.closed hi e.1
    have ih := outside_region (n := n) (i := winner n A i) (A := swap A i (winner n A i)) region ht hk
    exact ih.trans (swap_other _ (fun eq => hk (eq ▸ hi)) (fun eq => hk (eq ▸ ht)))
  · rfl
termination_by n+1-i
decreasing_by omega

theorem outside_subtree {n i k : ℕ} {A : ℕ → α} (hi : 1 ≤ i)
    (hk : ¬ Geometry.Descends i k) : heapify n i A k = A k :=
  outside_region (descendant_region hi) .root hk

/-- A tail-recursive loop exits at the first finished state. Fuel only
ensures termination of the definition. -/
def untilDone (n : ℕ) : ℕ → ℕ → (ℕ → α) → (ℕ → α)
  | 0, _, A => A
  | k+1, i, A =>
    let t := winner n A i
    if 0 < i ∧ i < t ∧ t ≤ n then untilDone n k t (swap A i t) else A

theorem untilDone_correct {n i fuel : ℕ} (A : ℕ → α)
    (h : (sift n i A).2 ≤ fuel) : untilDone n fuel i A = heapify n i A := by
  induction fuel generalizing i A with
  | zero =>
    rw [sift] at h
    rw [untilDone,heapify,sift]
    split_ifs at h ⊢
    · simp only at h; omega
    · rfl
  | succ k ih =>
    rw [sift] at h
    rw [untilDone,heapify,sift]
    split_ifs at h ⊢
    · exact ih _ (by simp only at h; omega)
    · rfl

theorem loop_heapify {n i : ℕ} (A : ℕ → α) (hi : 1 ≤ i) (hn : i ≤ n) :
    untilDone n (Nat.log 2 (n/i)) i A = heapify n i A :=
  untilDone_correct A (swaps_height hi hn A)

end CLRS.Heap.Build
