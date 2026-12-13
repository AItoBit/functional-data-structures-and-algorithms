import Linear.Lower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset

namespace CLRS.Linear.Lower
open Finset Real
variable {n : ℕ}

def input (σ : Order n) : Fin n → ℕ := fun i => (σ.symm i).val
def Correct (T : Tree n) := ∀ σ, Monotone (input σ ∘ (eval (input σ) T).1)

theorem output {T : Tree n} (h : Correct T) (σ : Order n) :
    (eval (input σ) T).1 = σ := by
  have i : Function.Injective (input σ) := fun _ _ e => σ.symm.injective (Fin.ext e)
  have unique (τ : Order n) (hm : Monotone (input σ ∘ τ)) : τ = sortBy (input σ) := by
    apply Tuple.eq_sort_iff.mpr
    exact ⟨hm,fun a b ha e => False.elim (ha.ne (τ.injective (i e)))⟩
  have mono : Monotone (input σ ∘ σ) := by simpa [input,Function.comp_def] using (show Monotone (fun i : Fin n => i.val) from fun _ _ h => h)
  exact (unique _ (h σ)).trans (unique _ mono).symm

def route (p : Fin n → ℕ) : Tree n → List Bool
  | .leaf _ => []
  | .ask i j l r => if p i ≤ p j then true :: route p l else false :: route p r

def atLeaf : Tree n → List Bool → Option (Order n)
  | .leaf σ, [] => some σ
  | .ask _ _ l _, true::bs => atLeaf l bs
  | .ask _ _ _ r, false::bs => atLeaf r bs
  | _, _ => none

theorem route_leaf (p : Fin n → ℕ) (T : Tree n) :
    atLeaf T (route p T) = some (eval p T).1 ∧ (route p T).length = (eval p T).2 := by
  induction T with
  | leaf => simp [route,atLeaf,eval]
  | ask i j l r il ir =>
    by_cases h : p i ≤ p j
    · simpa [route,atLeaf,eval,h] using il
    · simpa [route,atLeaf,eval,h] using ir

theorem route_injective {T : Tree n} (h : Correct T) :
    Function.Injective (fun σ => route (input σ) T) := by
  intro a b e
  change route (input a) T = route (input b) T at e
  have r := (route_leaf (input a) T).1
  rw [e,(route_leaf (input b) T).1,output h a,output h b] at r
  exact Option.some.inj r.symm

noncomputable def used (T : Tree n) := (univ : Finset (Order n)).image fun σ => route (input σ) T

theorem used_count {T : Tree n} (h : Correct T) : (used T).card = n.factorial := by
  classical
  rw [used,card_image_of_injective _ (route_injective h),card_univ]
  simp [Order,Fintype.card_perm]

theorem uniform_leaf {T : Tree n} (h : Correct T) (w : List Bool) :
    ((univ : Finset (Order n)).filter (fun σ => route (input σ) T = w)).card =
      if w ∈ used T then 1 else 0 := by
  classical
  split_ifs with b
  · obtain ⟨i,_,e⟩ := mem_image.mp b
    rw [show (univ : Finset (Order n)).filter (fun σ => route (input σ) T = w) = {i} by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,← e]
      exact (route_injective h).eq_iff,card_singleton]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro i hi
    exact b (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)

noncomputable def shortOrders (T : Tree n) (h : ℕ) := (univ : Finset (Order n)).filter
  (fun σ => (eval (input σ) T).2 ≤ h)

theorem fast_capacity {T : Tree n} (hc : Correct T) (h : ℕ) :
    (shortOrders T h).card ≤ 2^h := by
  refine (card_le_card ?_).trans (capacity T h)
  intro x hx
  have e := mem _ T _ (mem_filter.mp hx).2
  rwa [output hc x] at e

theorem restricted_capacity {T : Tree n} (S : Finset (Order n)) (h : ℕ)
    (hc : ∀ σ ∈ S, Monotone (input σ ∘ (eval (input σ) T).1))
    (ht : ∀ σ ∈ S, (eval (input σ) T).2 ≤ h) :
    S.card ≤ 2^h := by
  refine (card_le_card ?_).trans (capacity T h)
  intro x hx
  have e := mem _ T _ (ht x hx)
  have i : Function.Injective (input x) := fun _ _ e => x.symm.injective (Fin.ext e)
  have unique (τ : Order n) (hm : Monotone (input x ∘ τ)) : τ = sortBy (input x) := by
    apply Tuple.eq_sort_iff.mpr
    exact ⟨hm,fun a b ha e => False.elim (ha.ne (τ.injective (i e)))⟩
  have mono : Monotone (input x ∘ x) := by simpa [input,Function.comp_def] using (show Monotone (fun i : Fin n => i.val) from fun _ _ h => h)
  rwa [(unique _ (hc x hx)).trans (unique _ mono).symm] at e

end CLRS.Linear.Lower
