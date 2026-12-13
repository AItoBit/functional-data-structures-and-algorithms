import Mathlib.Data.Finset.Lattice.Fold
import OrderStats.Extrema
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! # Comparison certificates for selecting the extrema -/
namespace CLRS.OrderStats.Extrema
open Finset

abbrev Key (n : ℕ) := Fin n → ℕ
abbrev Edge (n : ℕ) := Fin n × Fin n

inductive Tree (n : ℕ) where
  | answer (lo hi : Fin n)
  | ask (i j : Fin n) (yes no : Tree n)

variable {n : ℕ}

/-- An edge records the smaller position followed by the larger.
A self-comparison records no information. -/
def edge (i j : Fin n) : List (Edge n) := if i = j then [] else [(i,j)]

def eval (A : Key n) : Tree n → (Fin n × Fin n) × List (Edge n) × ℕ
  | .answer lo hi => ((lo,hi),[],0)
  | .ask i j l r =>
    let z := if A i ≤ A j then eval A l else eval A r
    let e := if A i ≤ A j then edge i j else edge j i
    (z.1,e ++ z.2.1,z.2.2+1)

def CorrectMin (D : Tree n) := ∀ A : Key n, Function.Injective A →
  ∀ i, A (eval A D).1.1 ≤ A i

def CorrectMax (D : Tree n) := ∀ A : Key n, Function.Injective A →
  ∀ i, A i ≤ A (eval A D).1.2

theorem eval_same {A B : Key n} (D : Tree n)
    (h : ∀ i j, (i,j) ∈ (eval A D).2.1 → B i < B j) : eval B D = eval A D := by
  induction D with
  | answer => rfl
  | ask i j l r il ir =>
    by_cases hij : i = j
    · subst j
      simp only [eval,le_refl,if_true,edge,List.nil_append] at *
      rw [il h]
    by_cases a : A i ≤ A j
    · have b : B i ≤ B j := (h i j (by simp [eval,a,edge,hij])).le
      have e := il (fun p q hp => h p q (by simp [eval,a,hp]))
      simp [eval,a,b,e]
    · have b : ¬ B i ≤ B j := not_le.mpr (h j i (by simp [eval,a,edge,Ne.symm hij]))
      have e := ir (fun p q hp => h p q (by simp [eval,a,hp]))
      simp [eval,a,b,e]

theorem edge_strict {A : Key n} (D : Tree n) (hA : Function.Injective A)
    {i j : Fin n} (h : (i,j) ∈ (eval A D).2.1) : A i < A j := by
  induction D with
  | answer => simp [eval] at h
  | ask p q l r il ir =>
    by_cases e : A p ≤ A q
    · simp only [eval,if_pos e,List.mem_append] at h
      rcases h with h|h
      · unfold edge at h
        split at h
        · simp at h
        · rename_i hn
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
          exact e.lt_of_ne (hA.ne hn)
      · exact il h
    · simp only [eval,if_neg e,List.mem_append] at h
      rcases h with h|h
      · unfold edge at h
        split at h
        · simp at h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
          exact lt_of_not_ge e
      · exact ir h

def excludedMin (es : List (Edge n)) := (es.map Prod.snd).toFinset
def excludedMax (es : List (Edge n)) := (es.map Prod.fst).toFinset

/-- An item never found larger than another remains compatible with
being the minimum. Move it below every other key without changing the trace. -/
theorem min_certificate {D : Tree n} (hD : CorrectMin D) {A : Key n}
    (hA : Function.Injective A) {x : Fin n} (hx : x ≠ (eval A D).1.1) :
    x ∈ excludedMin (eval A D).2.1 := by
  by_contra hn
  let B : Key n := fun i => if i = x then 0 else A i+1
  have bi : Function.Injective B := by
    intro i j e
    unfold B at e
    split at e <;> split at e <;> first | omega | exact hA (by omega)
  have he := eval_same (B:=B) D (fun i j e => by
    have jx : j ≠ x := fun z => hn (by subst j; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,e,rfl⟩))
    have ea := edge_strict D hA e
    unfold B
    rw [if_neg jx]
    split <;> omega)
  have z := hD B bi x
  rw [he] at z
  simp [B,hx.symm] at z

/-- Dually, an item never found smaller may be moved above every other key. -/
theorem max_certificate {D : Tree n} (hD : CorrectMax D) {A : Key n}
    (hA : Function.Injective A) {x : Fin n} (hx : x ≠ (eval A D).1.2) :
    x ∈ excludedMax (eval A D).2.1 := by
  by_contra hn
  let M := (univ : Finset (Fin n)).sup A
  let B : Key n := fun i => if i = x then M+1 else A i
  have up (i : Fin n) : A i ≤ M := le_sup (mem_univ i)
  have bi : Function.Injective B := by
    intro i j e
    have I := up i
    have J := up j
    unfold B at e
    split at e <;> split at e <;> first | omega | exact hA e
  have he := eval_same (B:=B) D (fun i j e => by
    have ix : i ≠ x := fun z => hn (by subst i; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,e,rfl⟩))
    have eA := edge_strict D hA e
    unfold B
    rw [if_neg ix]
    have u := up i
    split <;> omega)
  have z := hD B bi x
  rw [he] at z
  simp [B,hx.symm] at z
  have u := up (eval A D).1.2
  omega

theorem min_count {D : Tree n} (hD : CorrectMin D) {A : Key n}
    (hA : Function.Injective A) :
    n-1 ≤ (excludedMin (eval A D).2.1).card := by
  have H := card_le_card (show univ.erase (eval A D).1.1 ⊆ excludedMin (eval A D).2.1 from
    fun _ hi => min_certificate hD hA (ne_of_mem_erase hi))
  simpa using H

theorem max_count {D : Tree n} (hD : CorrectMax D) {A : Key n}
    (hA : Function.Injective A) :
    n-1 ≤ (excludedMax (eval A D).2.1).card := by
  have H := card_le_card (show univ.erase (eval A D).1.2 ⊆ excludedMax (eval A D).2.1 from
    fun _ hi => max_certificate hD hA (ne_of_mem_erase hi))
  simpa using H

theorem trace_length (D : Tree n) (A : Key n) :
    (eval A D).2.1.length ≤ (eval A D).2.2 := by
  induction D with
  | answer => simp [eval]
  | ask i j l r il ir =>
    simp only [eval]
    split <;> simp only [List.length_append] <;> have E : (edge i j).length ≤ 1 := by simp [edge]; split <;> simp
    · omega
    · have F : (edge j i).length ≤ 1 := by simp [edge]; split <;> simp
      omega

theorem min_lower {D : Tree n} (hD : CorrectMin D) {A : Key n}
    (hA : Function.Injective A) : n-1 ≤ (eval A D).2.2 := by
  have H := min_count hD hA
  have h₁ := List.toFinset_card_le ((eval A D).2.1.map Prod.snd)
  rw [List.length_map] at h₁
  exact H.trans (h₁.trans (trace_length D A))

end CLRS.OrderStats.Extrema
