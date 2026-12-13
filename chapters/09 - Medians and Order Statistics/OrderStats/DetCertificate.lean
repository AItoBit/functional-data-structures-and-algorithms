import OrderStats.ExtremaDecision
import Mathlib.Logic.Relation

/-! # Exercise 9.3-4. Recover both sides from the comparison trace

Each observed comparison gives a directed edge from smaller to
larger. A path certifies ordering without another key comparison.
The proof moves ancestors or descendants across all unrelated keys
while preserving every observed outcome.
-/
namespace CLRS.OrderStats.Det
open Finset Extrema

variable {n : ℕ}

def Path (es : List (Edge n)) :=
  Relation.TransGen (fun i j => (i,j) ∈ es)

def Below (A : Key n) (p : Fin n) : Finset (Fin n) :=
  univ.filter (fun x => A x < A p)

def CorrectRank (D : Tree n) (i : ℕ) :=
  ∀ A : Key n, Function.Injective A → (Below A (eval A D).1.1).card = i

theorem path_strict {A : Key n} {es : List (Edge n)}
    (h : ∀ i j, (i,j) ∈ es → A i < A j) {i j : Fin n} (e : Path es i j) :
    A i < A j := by
  induction e with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

theorem path_iff (D : Tree n) {i : ℕ} (C : CorrectRank D i)
    (A : Key n) (injective : Function.Injective A) (y : Fin n) :
    let p := (eval A D).1.1
    let es := (eval A D).2.1
    (Path es y p ↔ A y < A p) ∧ (Path es p y ↔ A p < A y) := by
  classical
  intro p es
  have E (u v : Fin n) (h : (u,v) ∈ es) : A u < A v := edge_strict D injective h
  have H := C A injective
  change (Below A p).card = i at H
  constructor
  · refine ⟨path_strict E, fun hy => ?_⟩
    by_contra miss
    let M := (univ : Finset (Fin n)).sup A
    have ub (j : Fin n) : A j ≤ M := le_sup (mem_univ j)
    let good (j : Fin n) := Path es j p ∨ j = p
    have gp : good p := Or.inr rfl
    have gy : ¬good y := fun h => h.elim miss (fun h => (ne_of_lt hy) (congrArg A h))
    let B : Key n := fun j => if good j then A j else M+1+A j
    have BI : Function.Injective B := by
      intro a b e
      have ha := ub a
      have hb := ub b
      unfold B at e
      split at e <;> split at e <;> first | omega | exact injective (by omega)
    have G (a b : Fin n) (e : (a,b) ∈ es) : good b → good a := by
      rintro (q|q)
      · exact Or.inl (Relation.TransGen.head e q)
      · subst b
        exact Or.inl (.single e)
    have same := eval_same (A:=A) (B:=B) D (fun a b e => by
      have ht := E a b e
      have hb := ub b
      have ha := ub a
      unfold B
      split <;> split <;> first | omega | solve_by_elim)
    have HP := C B BI
    rw [same] at HP
    change (Below B p).card = i at HP
    have e (j : Fin n) (h : j ∈ Below B p) : j ∈ Below A p := by
      simp only [Below,mem_filter,mem_univ,true_and] at *
      unfold B at h
      rw [if_pos gp] at h
      have := ub p
      split at h <;> omega
    have bad : y ∉ Below B p := by
      simp only [Below,mem_filter,mem_univ,true_and]
      unfold B
      rw [if_pos gp,if_neg gy]
      have := ub p
      omega
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨e,fun eq => bad (eq ▸ (mem_filter.mpr ⟨mem_univ y,hy⟩ : y ∈ Below A p))⟩)
    omega
  · refine ⟨path_strict E, fun hy => ?_⟩
    by_contra miss
    let M := (univ : Finset (Fin n)).sup A
    have ub (j : Fin n) : A j ≤ M := le_sup (mem_univ j)
    let good (j : Fin n) := Path es p j ∨ j = p
    have gp : good p := Or.inr rfl
    have gy : ¬good y := fun h => h.elim miss (fun h => (ne_of_gt hy) (congrArg A h))
    let B : Key n := fun j => if good j then M+1+A j else A j
    have BI : Function.Injective B := by
      intro a b e
      have ha := ub a
      have hb := ub b
      unfold B at e
      split at e <;> split at e <;> first | omega | exact injective (by omega)
    have G (a b : Fin n) (e : (a,b) ∈ es) : good a → good b := by
      rintro (q|q)
      · exact Or.inl (.tail q e)
      · subst a
        exact Or.inl (.single e)
    have same := eval_same (A:=A) (B:=B) D (fun a b e => by
      have ht := E a b e
      have hb := ub b
      have ha := ub a
      unfold B
      split <;> split <;> first | omega | solve_by_elim)
    have HP := C B BI
    rw [same] at HP
    change (Below B p).card = i at HP
    have e (j : Fin n) (h : j ∈ Below A p) : j ∈ Below B p := by
      simp only [Below,mem_filter,mem_univ,true_and] at *
      unfold B
      rw [if_pos gp]
      have := ub j
      split <;> omega
    have ym : y ∈ Below B p := by
      simp only [Below,mem_filter,mem_univ,true_and]
      unfold B
      rw [if_pos gp,if_neg gy]
      have := ub y
      omega
    have bad : y ∉ Below A p := by simp [Below,not_lt_of_ge hy.le]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e,fun eq => bad (eq.symm ▸ ym)⟩)
    omega

end CLRS.OrderStats.Det
