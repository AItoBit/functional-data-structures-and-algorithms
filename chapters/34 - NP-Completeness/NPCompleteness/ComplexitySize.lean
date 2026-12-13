import NPCompleteness.ComplexityTM
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Turing

namespace CLRS.NPCompleteness

section TM2

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushBound : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBound q+1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ | .halt => 0

theorem stepAux_stack_bound [DecidableEq K] (q : TM2.Stmt Γ Λ σ)
    (v : σ) (s : ∀ i,List (Γ i)) (k : K) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length + pushBound q := by
  induction q generalizing v s with
  | push j f q ih =>
    rw [TM2.stepAux.eq_1,pushBound]
    apply (ih _ _).trans
    by_cases h : k=j
    · subst k
      simp [Function.update,Nat.add_assoc,Nat.add_comm 1]
    · simp [Function.update_of_ne h]
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    rw [TM2.stepAux.eq_3,pushBound]
    apply (ih _ _).trans
    apply Nat.add_le_add_right
    by_cases h : k=j
    · subst k
      simp [Function.update]
    · simp [Function.update_of_ne h]
  | load f q ih => exact ih _ _
  | branch f l r il ir =>
    rw [TM2.stepAux.eq_5,pushBound]
    cases e : f v with
    | false =>
      simpa only [e,cond_false] using (ir v s).trans
        (Nat.add_le_add_left (Nat.le_max_right (pushBound l) (pushBound r)) _)
    | true =>
      simpa only [e,cond_true] using (il v s).trans
        (Nat.add_le_add_left (Nat.le_max_left (pushBound l) (pushBound r)) _)
  | goto f => simp [pushBound]
  | halt => simp [pushBound]

end TM2

theorem finite_machine_step_budget (tm : FinTM2) :
    ∃ B : ℕ, ∀ x y, tm.step x = some y → ∀ k, (y.stk k).length ≤ (x.stk k).length+B := by
  letI : Fintype tm.Λ := tm.ΛFin
  let B := ∑ l : tm.Λ, pushBound (tm.m l)
  have size (l : tm.Λ) : pushBound (tm.m l) ≤ B := by
    exact Finset.single_le_sum (f:=fun l => pushBound (tm.m l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  refine ⟨B,fun x y h k => ?_⟩
  rcases x with ⟨state,v,s⟩
  cases state with
  | none => simp [FinTM2.step,TM2.step] at h
  | some l =>
    change some (TM2.stepAux (tm.m l) v s) = some y at h
    obtain rfl := Option.some.inj h
    exact (stepAux_stack_bound _ _ _ _).trans (Nat.add_le_add_left (size l) _)

theorem iterate_step_budget (tm : FinTM2) (B : ℕ)
    (h : ∀ x y, tm.step x = some y → ∀ k, (y.stk k).length ≤ (x.stk k).length+B)
    (n : ℕ) {x y : tm.Cfg} (e : (flip bind tm.step)^[n] (some x) = some y) (k : tm.K) :
    (y.stk k).length ≤ (x.stk k).length+B*n := by
  induction n generalizing y with
  | zero =>
    change some x = some y at e
    obtain rfl := Option.some.inj e
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at e
    change ((flip bind tm.step)^[n] (some x)).bind tm.step = some y at e
    cases p : (flip bind tm.step)^[n] (some x) with
    | none => rw [p] at e; simp at e
    | some z =>
      rw [p] at e
      have sz := h z y e k
      exact sz.trans (by
        have a := Nat.add_le_add_right (ih p) B
        simpa [Nat.mul_succ,Nat.add_assoc] using a)

private theorem initList_stack_bound (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (k : tm.K) : ((initList tm input).stk k).length ≤ input.length := by
  by_cases e : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList,e]

theorem tm_output_size {f : Word → Word} (hf : TMPoly wordEncoding wordEncoding f) :
    ∃ q : Polynomial ℕ, ∀ x, (f x).length ≤ q.eval x.length := by
  obtain ⟨h,_⟩ := hf
  obtain ⟨B,budget⟩ := finite_machine_step_budget h.tm
  refine ⟨Polynomial.X + Polynomial.C B * h.time,fun x => ?_⟩
  let input := List.map h.inputAlphabet.invFun (wordEncoding.encode x)
  let output := List.map h.outputAlphabet.invFun (wordEncoding.encode (f x))
  let p := h.outputsFun x
  have limit := iterate_step_budget h.tm B budget p.steps p.evals_in_steps h.tm.k₁
  have endlen : ((haltList h.tm output).stk h.tm.k₁).length = (f x).length := by
    simp [haltList,output,wordEncoding]
  have startlen : ((initList h.tm input).stk h.tm.k₁).length ≤ x.length := by
    simpa [input,wordEncoding] using initList_stack_bound h.tm input h.tm.k₁
  rw [endlen] at limit
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
  exact limit.trans (Nat.add_le_add startlen (Nat.mul_le_mul_left _ p.steps_le_m))

end CLRS.NPCompleteness
