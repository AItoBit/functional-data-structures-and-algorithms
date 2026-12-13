import NPCompleteness.GraphReductions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace CLRS.NPCompleteness.SubsetReduction

def count (b : Bool) : ℕ := if b then 1 else 0

def digits {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n))
    (pick : Fin n → Bool → Bool) (slack : Fin m → Bool → Bool) :
    Fin n ⊕ Fin m → ℕ :=
  Sum.elim (fun v => count (pick v false)+count (pick v true))
    (fun c => (∑ j, count (pick (f c j).var (f c j).positive)) +
      count (slack c false)+2*count (slack c true))

def goalDigits {n m : ℕ} : Fin n ⊕ Fin m → ℕ := Sum.elim (fun _ => 1) (fun _ => 4)

theorem digits_correct {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) :
    (∃ a : Fin n → Bool, ∀ c, ∃ j, (f c j).sat a) ↔
      ∃ pick slack, digits f pick slack = goalDigits := by
  constructor
  · rintro ⟨a,h⟩
    let pick (v : Fin n) (b : Bool) := decide (a v = b)
    let satisfied (c : Fin m) := ∑ j : Fin 3, count (pick (f c j).var (f c j).positive)
    have range (c : Fin m) : 1 ≤ satisfied c ∧ satisfied c ≤ 3 := by
      obtain ⟨j,hj⟩ := h c
      have low := Finset.single_le_sum (f := fun i : Fin 3 => count (pick (f c i).var (f c i).positive))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      have val : count (pick (f c j).var (f c j).positive) = 1 := by simp [pick,count,Literal.sat] at hj ⊢; exact hj
      dsimp only at low
      rw [val] at low
      refine ⟨low,?_⟩
      calc
        satisfied c ≤ ∑ _ : Fin 3, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by unfold count; split <;> omega)
        _ = 3 := by simp
    let slack (c : Fin m) (b : Bool) := if b then decide (satisfied c ≤ 2) else decide (satisfied c ≠ 2)
    refine ⟨pick,slack,funext fun i => ?_⟩
    cases i with
    | inl v =>
      cases hval : a v <;> simp [digits,goalDigits,pick,count,hval]
    | inr c =>
      have e : satisfied c = 1 ∨ satisfied c = 2 ∨ satisfied c = 3 := by have := range c; omega
      rcases e with e | e | e <;>
        change satisfied c + count (slack c false) + 2*count (slack c true) = 4 <;>
        simp [slack,e,count]
  · rintro ⟨pick,slack,eq⟩
    let a (v : Fin n) := pick v true
    have exactPick (v : Fin n) (b : Bool) : pick v b = true ↔ a v = b := by
      have e := congrFun eq (Sum.inl v)
      change count (pick v false)+count (pick v true)=1 at e
      cases h : pick v false <;> cases k : pick v true <;> cases b <;> simp_all [count,a]
    refine ⟨a,fun c => ?_⟩
    by_contra no
    have sums : (∑ j : Fin 3, count (pick (f c j).var (f c j).positive)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have nh : ¬ pick (f c j).var (f c j).positive = true :=
        fun yes => no ⟨j,(exactPick _ _).mp yes⟩
      cases b : pick (f c j).var (f c j).positive <;> simp_all [count]
    have e := congrFun eq (Sum.inr c)
    change (∑ j : Fin 3, count (pick (f c j).var (f c j).positive)) +
      count (slack c false)+2*count (slack c true) = 4 at e
    rw [sums] at e
    cases h : slack c false <;> cases k : slack c true <;> simp [count,h,k] at e

/-- Least significant digit first. -/
def pack : List ℕ → ℕ
  | [] => 0
  | a::as => a+10*pack as

theorem pack_injective {a b : List ℕ} (size : a.length=b.length)
    (lowA : ∀ x ∈ a, x < 10) (lowB : ∀ x ∈ b, x < 10)
    (eq : pack a = pack b) : a=b := by
  induction a generalizing b with
  | nil => simpa using size.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at size
    | cons y ys =>
      have xlt := lowA x (by simp)
      have ylt := lowB y (by simp)
      have h := congrArg (· % 10) eq
      simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt ylt] at h
      subst y
      simp only [pack] at eq
      have lr : pack xs = pack ys := by omega
      exact congrArg (x::·) (ih (by simpa using size) (fun z hz => lowA z (by simp [hz]))
        (fun z hz => lowB z (by simp [hz])) lr)

theorem pack_ofFn {k : ℕ} (v : Fin k → ℕ) :
    pack (List.ofFn v) = ∑ i, v i * 10^i.val := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [List.ofFn_succ,pack,ih,Fin.sum_univ_succ,Fin.val_zero,Nat.pow_zero,Nat.mul_one]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

def encode {n m : ℕ} (v : Fin n ⊕ Fin m → ℕ) : ℕ :=
  pack (List.ofFn fun i : Fin (n+m) => v (finSumFinEquiv.symm i))

theorem encoding_inj {n m : ℕ} {a b : Fin n ⊕ Fin m → ℕ}
    (aLow : ∀ i, a i < 10) (bLow : ∀ i, b i < 10)
    (h : encode a = encode b) : a=b := by
  have eq := pack_injective (a:=List.ofFn fun i : Fin (n+m) => a (finSumFinEquiv.symm i))
    (b:=List.ofFn fun i : Fin (n+m) => b (finSumFinEquiv.symm i)) (by simp)
    (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact aLow _)
    (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact bLow _) h
  funext j
  have e := congrArg (fun l : List ℕ => l[(finSumFinEquiv j).val]?) eq
  simpa using e

theorem digits_bounded {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n))
    (pick : Fin n → Bool → Bool) (slack : Fin m → Bool → Bool) (i : Fin n ⊕ Fin m) :
    digits f pick slack i < 10 := by
  have count_le (b : Bool) : count b ≤ 1 := by cases b <;> decide
  cases i with
  | inl v =>
    change count (pick v false)+count (pick v true) < 10
    have a := count_le (pick v false)
    have b := count_le (pick v true)
    omega
  | inr c =>
    change (∑ j, count (pick (f c j).var (f c j).positive)) +
      count (slack c false)+2*count (slack c true) < 10
    have le : (∑ j, count (pick (f c j).var (f c j).positive)) ≤ 3 := by
      calc
        _ ≤ ∑ _ : Fin 3, (1 : ℕ) := Finset.sum_le_sum (fun i _ => count_le _)
        _ = 3 := by simp
    have a := count_le (slack c false)
    have b := count_le (slack c true)
    omega

theorem encoded_reduction {n m : ℕ} (f : Fin m → Fin 3 → Literal (Fin n)) :
    (∃ a : Fin n → Bool, ∀ c, ∃ j, (f c j).sat a) ↔
      ∃ pick slack, encode (digits f pick slack) = encode (goalDigits (n:=n) (m:=m)) := by
  rw [digits_correct]
  constructor
  · rintro ⟨p,s,h⟩
    exact ⟨p,s,congrArg encode h⟩
  · rintro ⟨p,s,h⟩
    exact ⟨p,s,encoding_inj (digits_bounded f p s) (fun i => by cases i <;> simp [goalDigits]) h⟩

end CLRS.NPCompleteness.SubsetReduction
