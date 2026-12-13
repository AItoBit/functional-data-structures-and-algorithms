import Linear.Average
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Perm.Fin

namespace CLRS.Linear.Average

def laneLength (n k r : ℕ) := (n+k-1-r)/k

/-- Position i belongs to lane i % k at offset i / k. -/
def lanes (n k : ℕ) (hk : 0 < k) : Fin n ≃ Σ r : Fin k, Fin (laneLength n k r.val) where
  toFun i :=
    ⟨⟨i.val%k, Nat.mod_lt _ hk⟩, ⟨i.val/k, by
      unfold laneLength
      have ha := Nat.mod_add_div i.val k
      have hb := i.isLt
      have hc := Nat.mod_lt i.val hk
      apply Nat.lt_of_succ_le
      apply (Nat.le_div_iff_mul_le hk).2
      rw [Nat.succ_eq_add_one]
      rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm (i.val/k)]
      change k*(i.val/k)+k ≤ n+k-1-i.val%k
      omega⟩⟩
  invFun x :=
    ⟨x.1.val + k*x.2.val, by
      have h := x.2.isLt
      have hr := x.1.isLt
      unfold laneLength at h
      have hm := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
      have hd := Nat.div_mul_le_self (n+k-1-x.1.val) k
      rw [Nat.succ_eq_add_one,Nat.add_mul, Nat.one_mul,Nat.mul_comm x.2.val] at hm
      omega⟩
  left_inv i := Fin.ext (Nat.mod_add_div i.val k)
  right_inv := by
    rintro ⟨r,j⟩
    have e : (r.val + k*j.val)%k = r.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    have f : (r.val + k*j.val)/k = j.val := by
      rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt r.isLt,zero_add]
    apply Sigma.ext (Fin.ext e)
    exact (Fin.heq_ext_iff (congrArg (fun z : Fin k => laneLength n k z.val) (Fin.ext e))).mpr f

def lane {α : Type*} {n k : ℕ} (hk : 0 < k) (A : Fin n → α) (r : Fin k)
    (j : Fin (laneLength n k r.val)) : α := A ((lanes n k hk).symm ⟨r,j⟩)

def move {α : Type*} [LinearOrder α] {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    Equiv.Perm (Fin n) :=
  ((lanes n k hk).trans (Equiv.sigmaCongrRight fun r => Tuple.sort (lane hk A r))).trans
    (lanes n k hk).symm

def sortLanes {α : Type*} [LinearOrder α] {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :=
  A ∘ move hk A

def indexed {α : Type*} [Inhabited α] {n : ℕ} (A : Fin n → α) (i : ℕ) :=
  if hi : i < n then A ⟨i,hi⟩ else default

theorem lane_sorted {α : Type*} [LinearOrder α] {n k : ℕ} (hk : 0 < k)
    (A : Fin n → α) (r : Fin k) :
    Monotone (lane hk (sortLanes hk A) r) := by
  intro i j h
  have H := Tuple.monotone_sort (lane hk A r) h
  simpa only [lane,sortLanes,move,Function.comp_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.sigmaCongrRight_apply] using H

theorem move_perm {α : Type*} [LinearOrder α] {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    (List.ofFn (sortLanes hk A)).Perm (List.ofFn A) :=
  Equiv.Perm.ofFn_comp_perm (move hk A) A

theorem stride_iff {α : Type*} [Preorder α] [Inhabited α] {n k : ℕ} (hk : 0 < k)
    (A : Fin n → α) :
    KSorted (indexed A) n k ↔ ∀ r, Monotone (lane hk A r) := by
  constructor
  · intro h r a b hab
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
    have hbound : r.val + k*b.val < n := ((lanes n k hk).symm ⟨r,b⟩).isLt
    have aux (c : ℕ) (hc : c ≤ d) :
        indexed A (r.val+k*a.val) ≤ indexed A (r.val+k*(a.val+c)) := by
      induction c with
      | zero => simp
      | succ c ih =>
        have e : r.val+k*(a.val+c)+k < n := by
          have E := Nat.mul_le_mul_left k (show a.val+c+1 ≤ b.val by omega)
          rw [Nat.mul_add, Nat.mul_one] at E
          omega
        have F := h (r.val+k*(a.val+c)) e
        have he : r.val+k*(a.val+(c+1)) = r.val+k*(a.val+c)+k := by
          rw [← Nat.add_assoc,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
        rw [he]
        exact (ih (by omega)).trans F
    have aL : r.val+k*a.val < n := ((lanes n k hk).symm ⟨r,a⟩).isLt
    have C := aux d le_rfl
    rw [← hd] at C
    simpa only [indexed,dif_pos aL,dif_pos hbound] using C
  · intro H i hi
    have hi0 : i < n := by omega
    let x : Fin n := ⟨i,hi0⟩
    let y : Fin n := ⟨i+k,hi⟩
    let r : Fin k := ⟨i%k,Nat.mod_lt _ hk⟩
    let a : Fin (laneLength n k r.val) := (lanes n k hk x).2
    have e : (i+k)%k = i%k := Nat.add_mod_right _ _
    let b : Fin (laneLength n k r.val) := ⟨(i+k)/k,by
      have h := (lanes n k hk y).2.isLt
      change (i+k)/k < laneLength n k ((i+k)%k) at h
      simpa only [e] using h⟩
    have aa : (lanes n k hk).symm ⟨r,a⟩ = x := by exact (lanes n k hk).symm_apply_apply x
    have bb : (lanes n k hk).symm ⟨r,b⟩ = y := by
      apply Fin.ext
      change i%k + k*((i+k)/k) = i+k
      rw [← e]
      exact Nat.mod_add_div _ _
    have E := H r (show a ≤ b by change i/k ≤ (i+k)/k; exact Nat.div_le_div_right (Nat.le_add_right i k))
    simpa only [lane,aa,bb,indexed,dif_pos hi0,dif_pos hi] using E

theorem sortLanes_correct {α : Type*} [LinearOrder α] [Inhabited α] {n k : ℕ}
    (hk : 0 < k) (A : Fin n → α) :
    KSorted (indexed (sortLanes hk A)) n k ∧ (List.ofFn (sortLanes hk A)).Perm (List.ofFn A) :=
  ⟨(stride_iff hk _).2 (lane_sorted hk A),move_perm hk A⟩

end CLRS.Linear.Average
