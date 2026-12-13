import VEB.YFast
import Mathlib.Data.List.Sort

namespace CLRS.VEB.YFast

/-- Sorted array underlying a bounded-size group. The chapter uses a
balanced tree to support updates; arrays here implement the query interface. -/
structure Bucket where
  representative : ℕ
  keys : Array ℕ
  deriving Repr

def arrayBoundary (a : Array ℕ) (x : ℕ) (inclusive : Bool) : ℕ × ℕ :=
  boundary (fun i => (a[i]?).any (fun k => if inclusive then decide (k ≤ x) else decide (k < x))) 0 a.size

def bucketMin (b : Bucket) : Option ℕ := b.keys[0]?
def bucketMax (b : Bucket) : Option ℕ := b.keys[b.keys.size-1]?

def bucketPred (b : Bucket) (x : ℕ) : Option ℕ :=
  let i := (arrayBoundary b.keys x false).1
  if i = 0 then none else b.keys[i-1]?

def bucketSucc (b : Bucket) (x : ℕ) : Option ℕ :=
  b.keys[(arrayBoundary b.keys x true).1]?

def bucketMember (b : Bucket) (x : ℕ) : Bool :=
  b.keys[(arrayBoundary b.keys x false).1]? == some x

def arrayIsSorted (a : Array ℕ) : Prop :=
  ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j]

theorem arrayBoundary_spec (a : Array ℕ) (x : ℕ) (inclusive : Bool)
    (sorted : arrayIsSorted a) :
    IsBoundary (fun i => (a[i]?).any (fun k => if inclusive then decide (k ≤ x) else decide (k < x)))
      0 a.size (arrayBoundary a x inclusive).1 := by
  apply boundary_spec
  intro i j ij e
  by_cases hj : j < a.size
  · have hi : i < a.size := Nat.lt_of_le_of_lt ij hj
    have le := sorted i j hi hj ij
    have ei : a[i]? = some a[i] := Array.getElem?_eq_getElem hi
    have ej : a[j]? = some a[j] := Array.getElem?_eq_getElem hj
    rw [ej] at e
    rw [ei]
    cases inclusive <;> simp at e ⊢ <;> omega
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt hj)] at e
    contradiction

theorem arrayBoundary_probes (a : Array ℕ) (x : ℕ) (inclusive : Bool) :
    (arrayBoundary a x inclusive).2 ≤ Nat.log 2 a.size + 1 :=
  boundary_probes _ _ _

theorem bucketMember_correct (b : Bucket) (x : ℕ) (sorted : arrayIsSorted b.keys) :
    bucketMember b x = true ↔ ∃ j : ℕ, b.keys[j]? = some x := by
  unfold bucketMember
  set k := (arrayBoundary b.keys x false).1 with eq
  have ⟨hl,hu,ht,hf⟩ := arrayBoundary_spec b.keys x false sorted
  change k ≤ 0+b.keys.size at hu
  change ∀ i, 0 ≤ i → i < k → _ at ht
  change ∀ i, k ≤ i → i < 0+b.keys.size → _ at hf
  simp only [beq_iff_eq]
  constructor
  · exact fun e => ⟨k,e⟩
  · rintro ⟨j,hj⟩
    have jl : j < b.keys.size := by
      by_contra! h
      rw [Array.getElem?_eq_none h] at hj
      contradiction
    have jget : b.keys[j] = x := by simpa [Array.getElem?_eq_getElem jl] using hj
    have lk : k ≤ j := by
      by_contra! h
      have q := ht j (Nat.zero_le j) h
      simp [hj] at q
    have kl : k < b.keys.size := lk.trans_lt jl
    have q := hf k (Nat.le_refl k) (by omega)
    simp [Array.getElem?_eq_getElem kl] at q
    have xk : x ≤ b.keys[k] := by omega
    have kx := (sorted k j kl jl lk).trans_eq jget
    exact (Array.getElem?_eq_getElem kl).trans (congrArg some (Nat.le_antisymm kx xk))

theorem bucketPred_correct (b : Bucket) (x : ℕ) (sorted : arrayIsSorted b.keys)
    (out : ℕ) (h : bucketPred b x = some out) :
    out < x ∧ (∃ i : ℕ, b.keys[i]? = some out) ∧
      ∀ j k : ℕ, b.keys[j]? = some k → k < x → k ≤ out := by
  unfold bucketPred at h
  set i := (arrayBoundary b.keys x false).1 with eq
  have ⟨_,hu,ht,hf⟩ := arrayBoundary_spec b.keys x false sorted
  change i ≤ 0+b.keys.size at hu
  change ∀ j, 0 ≤ j → j < i → _ at ht
  change ∀ j, i ≤ j → j < 0+b.keys.size → _ at hf
  have ip : i ≠ 0 := by intro z; simp [z] at h
  simp only [if_neg ip] at h
  refine ⟨?_,⟨i-1,h⟩,?_⟩
  · have q := ht (i-1) (Nat.zero_le _) (by omega)
    simpa [h] using q
  · intro j k hj hx
    have jl : j < b.keys.size := by
      by_contra! hjl
      rw [Array.getElem?_eq_none hjl] at hj
      contradiction
    have ji : j ≤ i-1 := by
      by_contra! w
      have no := hf j (by omega) (by omega)
      simp [hj,hx] at no
    have il : i-1 < b.keys.size := by omega
    have le := sorted j (i-1) jl il ji
    simpa [← Option.some.inj (show some b.keys[j] = some k from (Array.getElem?_eq_getElem jl).symm.trans hj),
      ← Option.some.inj (show some b.keys[i-1] = some out from (Array.getElem?_eq_getElem il).symm.trans h)] using le

theorem bucketSucc_correct (b : Bucket) (x : ℕ) (sorted : arrayIsSorted b.keys)
    (out : ℕ) (h : bucketSucc b x = some out) :
    x < out ∧ (∃ i : ℕ, b.keys[i]? = some out) ∧
      ∀ j k : ℕ, b.keys[j]? = some k → x < k → out ≤ k := by
  unfold bucketSucc at h
  set i := (arrayBoundary b.keys x true).1 with eq
  have ⟨_,_,ht,hf⟩ := arrayBoundary_spec b.keys x true sorted
  change ∀ j, 0 ≤ j → j < i → _ at ht
  change ∀ j, i ≤ j → j < 0+b.keys.size → _ at hf
  have il : i < b.keys.size := by
    by_contra! w
    rw [Array.getElem?_eq_none w] at h
    contradiction
  refine ⟨?_,⟨i,h⟩,?_⟩
  · have q := hf i (Nat.le_refl i) (by omega)
    simp [h] at q
    omega
  · intro j k hj hx
    have jl : j < b.keys.size := by
      by_contra! w
      rw [Array.getElem?_eq_none w] at hj
      contradiction
    have ji : i ≤ j := by
      by_contra! w
      have q := ht j (Nat.zero_le j) w
      simp [hj] at q
      omega
    have le := sorted i j il jl ji
    simpa [← Option.some.inj (show some b.keys[j] = some k from (Array.getElem?_eq_getElem jl).symm.trans hj),
      ← Option.some.inj (show some b.keys[i] = some out from (Array.getElem?_eq_getElem il).symm.trans h)] using le

end CLRS.VEB.YFast
