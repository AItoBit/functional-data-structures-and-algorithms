import Heap.LargeLeaves
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace CLRS.Heap.Geometry
open Finset

/-- A rank threshold of any positive specified cardinality exists for
distinct keys. The marked positions use the chapter's one-based indices. -/
theorem threshold_exists {α : Type*} [LinearOrder α] {n k : ℕ} (A : ℕ → α)
    (hk : 0 < k) (hkn : k ≤ n) (inj : Set.InjOn A (Set.Icc 1 n)) :
    ∃ t : α, ((Icc 1 n).filter fun i => t ≤ A i).card = k := by
  let f : Fin n → α := fun i => A (i.val+1)
  let σ := Tuple.sort f
  let j : Fin n := ⟨n-k,by omega⟩
  let t := f (σ j)
  have he : Function.Injective f := by
    intro x y ex
    have e := inj (show x.val+1 ∈ Set.Icc 1 n from ⟨by omega,by omega⟩)
      (show y.val+1 ∈ Set.Icc 1 n from ⟨by omega,by omega⟩) ex
    exact Fin.ext (by omega)
  have hs : StrictMono (f ∘ σ) :=
    (Tuple.monotone_sort f).strictMono_of_injective (he.comp σ.injective)
  refine ⟨t,?_⟩
  have E : (Ico (n-k) n).card = k := by rw [Nat.card_Ico]; omega
  rw [← E]
  symm
  apply Finset.card_bij (fun i hi => (σ ⟨i,(mem_Ico.mp hi).2⟩).val+1)
  · intro i hi
    have jj : j ≤ (⟨i,(mem_Ico.mp hi).2⟩ : Fin n) := (mem_Ico.mp hi).1
    have hb := (σ (⟨i,(mem_Ico.mp hi).2⟩ : Fin n)).isLt
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs.monotone jj⟩
  · intro i hi l hl h
    have e : σ ⟨i,(mem_Ico.mp hi).2⟩ = σ ⟨l,(mem_Ico.mp hl).2⟩ := Fin.ext (by omega)
    exact congrArg Fin.val (σ.injective e)
  · intro y hy
    obtain ⟨hy,hA⟩ := mem_filter.mp hy
    obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
    let x : Fin n := σ.symm ⟨y-1,by omega⟩
    have e : (σ x).val+1 = y := by simp [x]; omega
    have hfx : f (σ x) = A y := congrArg A e
    have h : j ≤ x := hs.le_iff_le.mp (by change t ≤ f (σ x); simpa only [hfx] using hA)
    exact ⟨x.val,mem_Ico.mpr ⟨h,x.isLt⟩,e⟩

end CLRS.Heap.Geometry
