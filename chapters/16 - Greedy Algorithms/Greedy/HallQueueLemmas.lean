import Heap.QueueDelete
import Heap.Sort
import Mathlib.GroupTheory.Perm.Fin

namespace CLRS.Greedy.Activity.Halls

open CLRS.Heap

def active (n : ℕ) (A : ℕ → α) := List.ofFn fun i : Fin n => A (i.val+1)

-- Restrict the storage permutation to the live one-based heap prefix.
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

theorem active_put (A : ℕ → α) (n : ℕ) (x : α) :
    active (n+1) (Queue.put A (n+1) x) = active n A ++ [x] := by
  unfold active
  rw [List.ofFn_succ']
  have F (i : Fin n) : Queue.put A (n+1) x ((Fin.castSucc i).val+1) = A (i.val+1) := by
    change Queue.put A (n+1) x (i.val+1) = _
    simp only [Queue.put]
    have hi := i.isLt
    rw [if_neg (by omega)]
  rw [show (fun i : Fin n => Queue.put A (n+1) x ((Fin.castSucc i).val+1)) =
    (fun i : Fin n => A (i.val+1)) from funext F]
  simp [Queue.put,Fin.val_last]

theorem active_extract [LinearOrder α] {n : ℕ} {A B : ℕ → α} {x : α}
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
  have ex : (active n (Queue.put B n (A 1))).Perm (active n A) := by
    apply active_perm (σ:=σ) _ fix
    intro j hj hn'
    by_cases q : j = n
    · subst j; simp [Queue.put,z]
    · simpa [Queue.put,q] using inner j hj (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [active_put] at ex
  simpa only [Nat.succ_sub_one,List.append_nil] using List.perm_middle.symm.trans ex

theorem active_insert [LinearOrder α] (A : ℕ → α) (n : ℕ) (x : α) :
    (active (n+1) (Queue.insert A n x)).Perm (x :: active n A) := by
  obtain ⟨σ,h,f⟩ := Queue.rise_perm A (n+1) (n+1) x (by omega)
  have ex := active_perm (n:=n+1) (σ:=σ) (fun j _ _ => h j) f
  rw [active_put] at ex
  exact ex.trans
    (by simpa only [List.append_nil] using (List.perm_middle :
      (active n A ++ x::[]).Perm (x :: (active n A ++ []))))

end CLRS.Greedy.Activity.Halls
