import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Set.Basic

/-! Chapter 1, "Basics", by Tobias Nipkow, in Functional Data Structures and Algorithms. -/

namespace FunctionalDataStructures.Basics

/-! ## 1.1–1.3 · Programs, types, and notation -/

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

example : Bool := true && !false
example : Nat → Nat → Nat := (· + ·)
example (a : α) : (a, ()).1 = a := rfl
example (b : β) : ((), b).2 = b := rfl
example (a : α) : ([a] : List α).length = 1 := rfl
example (n : Nat) : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
example (a : α) : ([a] : List α).head? = some a := rfl
example : ([] : List α).head? = none := rfl
example (s t : Set α) : s ∪ t = t ∪ s := Set.union_comm s t
example (s t : Set α) : s \ t = {x | x ∈ s ∧ x ∉ t} := rfl
example (s : Set α) : sᶜ = {x | x ∉ s} := rfl

theorem implication_iff_conjunction (P Q R : Prop) :
    (P → Q → R) ↔ (P ∧ Q → R) :=
  ⟨fun h hpq => h hpq.1 hpq.2, fun h hp hq => h ⟨hp, hq⟩⟩

def update [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) : β :=
  if x = a then b else f x

@[simp] theorem update_same [DecidableEq α] (f : α → β) (a : α) (b : β) :
    update f a b a = b := by simp [update]

theorem update_other [DecidableEq α] (f : α → β) (a x : α) (b : β)
    (h : x ≠ a) : update f a b x = f x := by simp [update, h]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def namedTail : List α → List α
  | _ :: (ys@(_ :: zs)) => ys ++ zs
  | _ => []

example (x y : α) (zs : List α) :
    namedTail (x :: y :: zs) = (let ys := y :: zs; ys ++ zs) := rfl

theorem nat_to_int_injective : Function.Injective (fun n : Nat => (n : Int)) :=
  Nat.cast_injective

theorem nat_to_real_injective : Function.Injective (fun n : Nat => (n : ℝ)) := Nat.cast_injective

example (m n : Nat) : ((m + n : Nat) : ℝ) = (m : ℝ) + (n : ℝ) := by simp
example (m n : Nat) (h : n ≤ m) : ((m - n : Nat) : ℝ) = (m : ℝ) - (n : ℝ) :=
  Nat.cast_sub h
example : ((0 - 1 : Nat) : ℝ) ≠ (0 : ℝ) - 1 := by simp
example (i : Int) (h : i < 0) : i.toNat = 0 := by omega
example (i : Int) (h : 0 ≤ i) : (i.toNat : Int) = i := by omega

def multisetSupport (M : Multiset α) : Set α := {x | x ∈ M}

example : Multiset α := 0
example (a : α) (M : Multiset α) : a ∈ a ::ₘ M := by simp
example (M N : Multiset α) : (M + N).card = M.card + N.card := Multiset.card_add M N
example [DecidableEq α] (x : α) (M N : Multiset α) :
    (M + N).count x = M.count x + N.count x := by simp
example (xs : List α) : (xs : Multiset α).card = xs.length := by simp
example (x : α) (M : Multiset α) : x ∈ multisetSupport M ↔ x ∈ M := Iff.rfl
example (f : α → β) (M : Multiset α) : (M.map f).card = M.card := by simp
example (P : α → Prop) [DecidablePred P] (M : Multiset α) (x : α) :
    x ∈ M.filter P ↔ x ∈ M ∧ P x := by simp [and_comm]

def multisetSum [AddCommMonoid β] (f : α → β) (M : Multiset α) : β := (M.map f).sum

/-! ## 1.4 · Structural and computation induction -/

theorem append_assoc (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem length_append (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, ih]
    omega

def gcd (m n : Nat) : Nat :=
  if _h : n = 0 then m else gcd n (m % n)
termination_by n
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem gcd_equation (m n : Nat) :
    gcd m n = if n = 0 then m else gcd n (m % n) := by
  exact gcd.eq_def m n

theorem gcd_computation_induction (P : Nat → Nat → Prop)
    (step : ∀ m n, (n ≠ 0 → P n (m % n)) → P m n) (m n : Nat) : P m n :=
  step m n fun _h => gcd_computation_induction P step n (m % n)
termination_by n
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-! ## 1.5 · Running time

Sequencing adds costs, including the costs of argument evaluation, let bindings,
and case scrutinees. A primitive or constructor adds zero after its arguments
have been evaluated. Entering a recursive equation adds one. An inlined
nonrecursive equation uses the cost of its body directly.
-/

structure Counted (α : Type u) where
  value : α
  calls : Nat

namespace Counted

def pure (a : α) : Counted α := ⟨a, 0⟩

def bind (e : Counted α) (k : α → Counted β) : Counted β :=
  let result := k e.value
  ⟨result.value, e.calls + result.calls⟩

def enter (body : Counted α) : Counted α := ⟨body.value, body.calls + 1⟩

theorem bind_calls (e : Counted α) (k : α → Counted β) :
    (bind e k).calls = e.calls + (k e.value).calls := rfl

def branch (test : Counted Bool) (yes no : Unit → Counted α) : Counted α :=
  bind test fun b => if b then yes () else no ()

def caseOption (e : Counted (Option α)) (onNone : Unit → Counted β)
    (onSome : α → Counted β) : Counted β :=
  bind e fun x => match x with
    | none => onNone ()
    | some a => onSome a

theorem call_two_args (a : Counted α) (b : Counted β) (f : α → β → Counted γ) :
    (bind a fun x => bind b fun y => f x y).calls =
      a.calls + b.calls + (f a.value b.value).calls := by
  simp only [bind, Nat.add_assoc]

theorem branch_calls (test : Counted Bool) (yes no : Unit → Counted α) :
    (branch test yes no).calls =
      test.calls + (if test.value then (yes ()).calls else (no ()).calls) := by
  cases test with
  | mk value calls => cases value <;> rfl

theorem caseOption_calls (e : Counted (Option α)) (onNone : Unit → Counted β)
    (onSome : α → Counted β) :
    (caseOption e onNone onSome).calls = e.calls + (match e.value with
    | none => (onNone ()).calls
    | some a => (onSome a).calls) := by
  cases e with
  | mk value calls => cases value <;> rfl

end Counted

def appendCounted : List α → List α → Counted (List α)
  | [], ys => Counted.enter (Counted.pure ys)
  | x :: xs, ys => Counted.enter <|
      Counted.bind (appendCounted xs ys) fun result => Counted.pure (x :: result)

theorem appendCounted_value (xs ys : List α) : (appendCounted xs ys).value = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

def Tappend (xs ys : List α) : Nat := (appendCounted xs ys).calls

@[simp] theorem Tappend_eq (xs ys : List α) : Tappend xs ys = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Tappend xs ys + 0 + 1 = xs.length + 1 + 1
    rw [ih, Nat.add_zero]

def rev : List α → List α
  | [] => []
  | x :: xs => rev xs ++ [x]

@[simp] theorem length_rev (xs : List α) : (rev xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rev, length_append, ih]

def revCounted : List α → Counted (List α)
  | [] => Counted.enter (Counted.pure [])
  | x :: xs => Counted.enter <|
      Counted.bind (revCounted xs) fun result => appendCounted result [x]

theorem revCounted_value (xs : List α) : (revCounted xs).value = rev xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (appendCounted (revCounted xs).value [x]).value = rev xs ++ [x]
    rw [appendCounted_value, ih]

def Trev (xs : List α) : Nat := (revCounted xs).calls

@[simp] theorem Trev_nil : Trev ([] : List α) = 1 := rfl

theorem Trev_cons (x : α) (xs : List α) :
    Trev (x :: xs) = Trev xs + Tappend (rev xs) [x] + 1 := by
  change Trev xs + Tappend (revCounted xs).value [x] + 1 = _
  rw [revCounted_value]

theorem Trev_double (xs : List α) :
    2 * Trev xs = (xs.length + 1) * (xs.length + 2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Trev_cons, Tappend_eq, length_rev, List.length_cons]
    simp only [Nat.add_mul, Nat.mul_add] at ih ⊢
    omega

theorem Trev_exact (xs : List α) :
    Trev xs = ((xs.length + 1) * (xs.length + 2)) / 2 := by
  have h := Trev_double xs
  omega

theorem Trev_quadratic_bound (xs : List α) :
    Trev xs ≤ (xs.length + 1) ^ 2 := by
  have h := Trev_double xs
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at h ⊢
  omega

def itrev : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => itrev xs (x :: ys)

def itrevCounted : List α → List α → Counted (List α)
  | [], ys => Counted.enter (Counted.pure ys)
  | x :: xs, ys => Counted.enter (itrevCounted xs (x :: ys))

theorem itrevCounted_value (xs ys : List α) :
    (itrevCounted xs ys).value = itrev xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => exact ih (x :: ys)

def Titrev (xs ys : List α) : Nat := (itrevCounted xs ys).calls

@[simp] theorem Titrev_eq (xs ys : List α) : Titrev xs ys = xs.length + 1 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    change Titrev xs (x :: ys) + 1 = xs.length + 1 + 1
    rw [ih]

theorem itrev_eq (xs ys : List α) : itrev xs ys = rev xs ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    change itrev xs (x :: ys) = (rev xs ++ [x]) ++ ys
    rw [ih, append_assoc]
    rfl

theorem rev_eq_itrev (xs : List α) : rev xs = itrev xs [] := by
  simp [itrev_eq]

/-! ## 1.5.2–1.5.3 · Conditional running-time bounds

Each element of the cost list accounts for all work charged to one counted
call. A uniform upper bound on those charges transfers the chapter's call
bounds to linear and quadratic bounds on the total charged cost.
-/

theorem sum_call_cost_le (costs : List Nat) (budget : Nat)
    (h : ∀ c ∈ costs, c ≤ budget) : costs.sum ≤ budget * costs.length := by
  induction costs with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem reversal_budget (xs : List α) (costs : List Nat) (budget : Nat)
    (h : ∀ c ∈ costs, c ≤ budget) (hlen : costs.length = Trev xs) :
    costs.sum ≤ budget * (xs.length + 1) ^ 2 := by
  calc
    costs.sum ≤ budget * costs.length := sum_call_cost_le costs budget h
    _ = budget * Trev xs := by rw [hlen]
    _ ≤ budget * (xs.length + 1) ^ 2 := Nat.mul_le_mul_left budget (Trev_quadratic_bound xs)

theorem iterative_reversal_budget (xs ys : List α) (costs : List Nat)
    (budget : Nat) (h : ∀ c ∈ costs, c ≤ budget) (hlen : costs.length = Titrev xs ys) :
    costs.sum ≤ budget * (xs.length + 1) := by
  simpa only [hlen, Titrev_eq] using sum_call_cost_le costs budget h

end FunctionalDataStructures.Basics
