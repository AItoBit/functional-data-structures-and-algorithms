import OrderStats.Largest
import Heap.QueueDelete
import Heap.Sort
import Mathlib.GroupTheory.Perm.Fin

/-! # The heap-based method
The underlying indexed storage is represented by a one-based function.
Each deletion saves the maximum and repairs the remaining prefix. -/
namespace CLRS.OrderStats.Largest
open CLRS.Heap
variable {α : Type*} [LinearOrder α]

def active (n : ℕ) (A : ℕ → α) := List.ofFn fun i : Fin n => A (i.val+1)

omit [LinearOrder α] in
theorem active_perm {n : ℕ} {A B : ℕ → α} {σ : Equiv.Perm ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → B j = A (σ j))
    (hf : ∀ j, n < j ∨ j = 0 → σ j = j) :
    (active n B).Perm (active n A) := by
  let f (i : Fin n) : Fin n :=
    ⟨σ (i.val+1)-1,by
      have u := Sort.index_le hf (by omega : i.val+1 ≤ n)
      have p := Sort.index_pos hf (by omega : 1 ≤ i.val+1)
      omega⟩
  have eq (i : Fin n) : (f i).val+1 = σ (i.val+1) := by
    have H := Sort.index_pos hf (by omega : 1 ≤ i.val+1)
    change σ (i.val+1)-1+1 = _
    omega
  have F : Function.Injective f := by
    intro i j e
    have V := congrArg (fun z : Fin n => z.val+1) e
    change (f i).val+1 = (f j).val+1 at V
    rw [eq,eq] at V
    have E := σ.injective V
    exact Fin.ext (by omega)
  let π := Equiv.ofBijective f ⟨F,Finite.surjective_of_injective F⟩
  have H (i : Fin n) : B (i.val+1) = A ((π i).val+1) := by
    change _ = A ((f i).val+1)
    rw [eq,h _ (by omega) (by omega)]
  unfold active
  rw [show (fun i : Fin n => B (i.val+1)) = (fun i : Fin n => A (i.val+1)) ∘ π from funext H]
  exact Equiv.Perm.ofFn_comp_perm _ _

omit [LinearOrder α] in
theorem active_fromList [Inhabited α] (xs : List α) :
    active xs.length (Sort.fromList xs) = xs := by
  apply List.ext_getElem
  · simp [active]
  · intro j h _
    simp [active,Sort.fromList,List.getElem?_eq_getElem]

theorem active_extract {n : ℕ} {A B : ℕ → α} {x : α}
    (hn : 0 < n) (h : Queue.extract A n = some (x,B)) :
    (x :: active (n-1) B).Perm (active n A) := by
  obtain ⟨D,e,σ,z,inner,fix⟩ := Queue.extract_perm A n hn
  rw [h] at e
  have E := Option.some.inj e
  have xx := congrArg Prod.fst E
  have bb := congrArg Prod.snd E
  dsimp at xx bb
  subst x
  subst D
  let C := Queue.put B n (A 1)
  have ex : (active n C).Perm (active n A) := by
    apply active_perm (σ:=σ) _ fix
    intro j hj hn'
    by_cases q : j = n
    · subst j; simp [C,Queue.put,z]
    · simpa [C,Queue.put,q] using inner j hj (by omega)
  have V : active n C = active (n-1) B ++ [A 1] := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    unfold active
    rw [List.ofFn_succ']
    simp only [Nat.succ_sub_one]
    have F (i : Fin m) : C ((Fin.castSucc i).val+1) = B (i.val+1) := by
      have hi := i.isLt
      change Queue.put B (m+1) (A 1) (i.val+1) = _
      simp only [Queue.put]
      rw [if_neg (by omega)]
    rw [show (fun i : Fin m => C ((Fin.castSucc i).val+1)) =
      (fun i => B (i.val+1)) from funext F]
    simp [C,Queue.put,Fin.val_last]
  rw [V] at ex
  simpa only [List.append_nil] using List.perm_middle.symm.trans ex

def drain : ℕ → ℕ → (ℕ → α) → List α × (ℕ → α) × ℕ
  | 0, _, A => ([],A,0)
  | i+1, n, A =>
    match Queue.extract A n with
    | none => ([],A,0)
    | some (x,B) =>
      let r := drain i (n-1) B
      (x::r.1,r.2.1,Queue.extractVisits A n + r.2.2)

theorem drain_correct {i n : ℕ} {A : ℕ → α} (H : Queue.IsHeap A n) (hi : i ≤ n) :
    let r := drain i n A
    r.1.length = i ∧ r.1.Pairwise (· ≥ ·) ∧
      (r.1 ++ active (n-i) r.2.1).Perm (active n A) ∧
      (∀ a ∈ r.1, ∀ b ∈ active (n-i) r.2.1, b ≤ a) ∧
      r.2.2 ≤ i*(Nat.log 2 n+1) := by
  induction i generalizing n A with
  | zero => simp [drain]
  | succ i ih =>
    have hn : 0 < n := by omega
    obtain ⟨B,e,heap,top⟩ := Queue.extract_correct H hn
    obtain ⟨len,ord,perm,cross,w⟩ := ih heap (by omega : i ≤ n-1)
    let r := drain i (n-1) B
    have E : n-(i+1) = n-1-i := by omega
    have top' (x : α) (hx : x ∈ active n A) : x ≤ A 1 := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact top _ (by omega) (by omega)
    have top'' (x : α) (hx : x ∈ r.1 ++ active (n-1-i) r.2.1) : x ≤ A 1 :=
      top' x ((active_extract hn e).mem_iff.mp
        (List.mem_cons_of_mem _ (perm.mem_iff.mp hx)))
    have hh := Queue.extractVisits_bound A n
    have logM := Nat.log_mono_right (b:=2) (Nat.sub_le n 1)
    have ww := w.trans (Nat.mul_le_mul_left i (Nat.add_le_add_right logM 1))
    rw [drain,e]
    change r.1.length+1 = i+1 ∧ (A 1::r.1).Pairwise (· ≥ ·) ∧
      ((A 1::r.1) ++ active (n-(i+1)) r.2.1).Perm (active n A) ∧
      (∀ a ∈ A 1::r.1, ∀ b ∈ active (n-(i+1)) r.2.1, b ≤ a) ∧
      Queue.extractVisits A n+r.2.2 ≤ (i+1)*(Nat.log 2 n+1)
    rw [E]
    refine ⟨by rw [len],List.pairwise_cons.mpr ⟨fun x hx => top'' x (List.mem_append_left _ hx),ord⟩,
      (perm.cons _).trans (active_extract hn e),?_,?_⟩
    · intro a ha b hb
      rcases List.mem_cons.mp ha with h|h
      · subst a
        exact top'' b (List.mem_append_right _ hb)
      · exact cross a h b hb
    · rw [Nat.add_mul,Nat.one_mul]
      change r.2.2 ≤ _ at ww
      omega

def heapThenExtract [Inhabited α] (xs : List α) (i : ℕ) :=
  drain i xs.length (Build.build xs.length (Sort.fromList xs))

theorem heapThenExtract_correct [Inhabited α] (xs : List α) {i : ℕ} (hi : i ≤ xs.length) :
    (heapThenExtract xs i).1 = sortThenTake xs i := by
  let n := xs.length
  let A := Sort.fromList xs
  have H := Queue.heap_iff.mpr (Build.build_correct n A)
  obtain ⟨len,ord,p,cross,_⟩ := drain_correct H hi
  let r := heapThenExtract xs i
  let rest := active (n-i) r.2.1
  have inputP : (active n (Build.build n A)).Perm xs := by
    obtain ⟨σ,e,f⟩ := Build.build_perm n A
    exact (active_perm (fun j _ _ => e j) f).trans (active_fromList xs ▸ List.Perm.refl _)
  have H₂ : r.1 ++ descending rest = descending xs := by
    apply List.eq_of_perm_of_sorted (r := (@LE.le (OrderDual α) _))
    · exact ((((descending_perm rest).append_left r.1).trans p).trans inputP).trans
        (descending_perm xs).symm
    · apply List.pairwise_append.mpr
      exact ⟨ord,descending_sorted rest,fun a ha b hb =>
        cross a ha b ((descending_perm rest).mem_iff.mp hb)⟩
    · exact descending_sorted xs
  unfold sortThenTake
  change r.1 = (descending xs).take i
  have R : r.1.length = i := len
  rw [← H₂,← R,List.take_left]

def heapWork [Inhabited α] (xs : List α) (i : ℕ) :=
  (Build.counted xs.length (xs.length/2) (Sort.fromList xs)).2 + (heapThenExtract xs i).2.2

theorem heapWork_bound [Inhabited α] (xs : List α) {i : ℕ} (hi : i ≤ xs.length) :
    heapWork xs i ≤ xs.length/2+xs.length+i*(Nat.log 2 xs.length+1) := by
  have A := (Build.build_linear xs.length (Sort.fromList xs)).2
  have H := Queue.heap_iff.mpr (Build.build_correct xs.length (Sort.fromList xs))
  have B := (drain_correct H hi).2.2.2.2
  exact Nat.add_le_add A B

end CLRS.OrderStats.Largest
