import Mathlib.Algebra.BigOperators.Fin
import Linear.CountStable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/-! # In-place cycle placement

The cursor of each block points at its first unfilled position. If the
current record belongs to a different block, swap it into the first
unfilled position of its own block. The same operation also works when
the position is already in its correct block. -/
namespace CLRS.Linear.Count
open Finset
variable {α : Type*} {k n : ℕ}

structure Plan (k n : ℕ) where
  start : Fin k → ℕ
  stop : Fin k → ℕ
  ordered : ∀ i j, i < j → stop i ≤ start j
  valid : ∀ i, start i ≤ stop i ∧ stop i ≤ n

def number (key : α → Fin k) (A : ℕ → α) (n : ℕ) (i : Fin k) :=
  ((range n).filter fun q => key (A q) = i).card

theorem swap_number (key : α → Fin k) (A : ℕ → α) {p q : ℕ}
    (hp : p < n) (hq : q < n) (i : Fin k) :
    number key (exchange A p q) n i = number key A n i := by
  unfold number
  apply Finset.card_bij (fun a _ => Equiv.swap p q a)
  · intro a ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have H := mem_range.mp ha
    have hz : (Equiv.swap p q a) < n := by
      by_cases x : a = p
      · simpa [x] using hq
      · by_cases y : a = q
        · simpa [y] using hp
        · simpa [Equiv.swap_apply_of_ne_of_ne x y] using H
    exact mem_filter.mpr ⟨mem_range.mpr hz,e⟩
  · intro a _ b _ e
    exact (Equiv.swap p q).injective e
  · intro a ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have H := mem_range.mp ha
    have hz : (Equiv.swap p q a) < n := by
      by_cases x : a = p
      · simpa [x] using hq
      · by_cases y : a = q
        · simpa [y] using hp
        · simpa [Equiv.swap_apply_of_ne_of_ne x y] using H
    refine ⟨Equiv.swap p q a,mem_filter.mpr ⟨mem_range.mpr hz,?_⟩,by simp⟩
    simpa [exchange] using e

def Inv (P : Plan k n) (key : α → Fin k) (C : Vector ℕ k) (A : ℕ → α) : Prop :=
  (∀ i : Fin k, P.start i ≤ C[i.val] ∧ C[i.val] ≤ P.stop i) ∧
  (∀ (i : Fin k) (p : ℕ), P.start i ≤ p → p < C[i.val] → key (A p) = i) ∧
  ∀ i : Fin k, number key A n i = P.stop i-P.start i

theorem not_filled (P : Plan k n) (C : Vector ℕ k) {i j : Fin k} {p : ℕ}
    (hi : P.start i ≤ p) (hp : p < P.stop i) (hpi : C[i.val] ≤ p)
    (hj : C[j.val] ≤ P.stop j) :
    ¬ (P.start j ≤ p ∧ p < C[j.val]) := by
  rcases lt_trichotomy i j with l|l|l
  · have := P.ordered _ _ l
    omega
  · subst j
    omega
  · have := P.ordered _ _ l
    omega

theorem cursor_room {P : Plan k n} {key : α → Fin k} {C : Vector ℕ k} {A : ℕ → α}
    (h : Inv P key C A) (i : Fin k) (hi : C[i.val] < P.stop i) :
    C[(key (A C[i.val])).val] < P.stop (key (A C[i.val])) := by
  let p := C[i.val]
  let j := key (A p)
  by_contra! hclose
  have hc : C[j.val] = P.stop j := le_antisymm (h.1 j).2 hclose
  have hf : ¬ (P.start j ≤ p ∧ p < C[j.val]) :=
    not_filled P C (h.1 i).1 hi le_rfl (h.1 j).2
  have hout : p ∉ Ico (P.start j) (P.stop j) := by
    simpa only [hc,mem_Ico] using hf
  let S := (range n).filter fun q => key (A q) = j
  have hs : insert p (Ico (P.start j) (P.stop j)) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_le (P.valid i).2),rfl⟩
    · obtain ⟨lo,up⟩ := mem_Ico.mp e
      exact mem_filter.mpr ⟨mem_range.mpr (up.trans_le (P.valid j).2),
        h.2.1 j x lo (by rwa [hc])⟩
  have m := card_le_card hs
  rw [card_insert_of_not_mem hout,Nat.card_Ico] at m
  have e := h.2.2 j
  change S.card = _ at e
  omega

def advance (C : Vector ℕ k) (j : Fin k) :=
  C.set j (C[j.val]+1) j.isLt

def cycle (key : α → Fin k) (C : Vector ℕ k) (A : ℕ → α) (i : Fin k) :=
  let p := C[i.val]
  let j := key (A p)
  (advance C j, exchange A p C[j.val])

theorem cycle_inv {P : Plan k n} {key : α → Fin k} {C : Vector ℕ k} {A : ℕ → α}
    (h : Inv P key C A) (i : Fin k) (hi : C[i.val] < P.stop i) :
    Inv P key (cycle key C A i).1 (cycle key C A i).2 := by
  let p := C[i.val]
  let j := key (A p)
  let q := C[j.val]
  have hq : q < P.stop j := cursor_room h i hi
  change Inv P key (advance C j) (exchange A p q)
  have old_fixed (l : Fin k) (u : ℕ) (hl : P.start l ≤ u) (hu : u < C[l.val]) :
      exchange A p q u = A u := by
    apply exchange_other
    · intro e; subst u
      exact not_filled P C (h.1 i).1 hi le_rfl (h.1 l).2 ⟨hl,hu⟩
    · intro e; subst u
      exact not_filled P C (h.1 j).1 hq le_rfl (h.1 l).2 ⟨hl,hu⟩
  refine ⟨?_,?_,?_⟩
  · intro l
    by_cases e : j = l
    · subst l
      simp only [advance,Vector.getElem_set_self]
      have := (h.1 j).1
      omega
    · have e' : j.val ≠ l.val := fun ev => e (Fin.ext ev)
      simpa [advance,Vector.getElem_set_ne _ _ e'] using h.1 l
  · intro l u hl hu
    by_cases e : j = l
    · subst l
      simp only [advance,Vector.getElem_set_self] at hu
      by_cases eq : u = q
      · subst u; simp [j]
      · have hb : u < C[j.val] := by omega
        rw [old_fixed j u hl hb]
        exact h.2.1 j u hl hb
    · have e' : j.val ≠ l.val := fun ev => e (Fin.ext ev)
      simp only [advance,Vector.getElem_set_ne _ _ e'] at hu
      rw [old_fixed l u hl hu]
      exact h.2.1 l u hl hu
  · intro l
    rw [swap_number key A (hi.trans_le (P.valid i).2) (hq.trans_le (P.valid j).2)]
    exact h.2.2 l


theorem cycle_perm {P : Plan k n} {key : α → Fin k} {C : Vector ℕ k} {A : ℕ → α}
    (h : Inv P key C A) (i : Fin k) (hi : C[i.val] < P.stop i) :
    Permutes n A (cycle key C A i).2 :=
  exchange_perm A (hi.trans_le (P.valid i).2) ((cursor_room h i hi).trans_le (P.valid _).2)

def deficit (P : Plan k n) (C : Vector ℕ k) : ℕ := ∑ i : Fin k, (P.stop i - C[i.val])

theorem advanced_deficit (P : Plan k n) (C : Vector ℕ k) (j : Fin k) (h : C[j.val] < P.stop j) :
    deficit P C = deficit P (advance C j) + 1 := by
  let f (i : Fin k) := P.stop i - C[i.val]
  let g (i : Fin k) := P.stop i - (advance C j)[i.val]
  change ∑ i, f i = (∑ i, g i)+1
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ g (mem_univ j)]
  have he : (∑ i ∈ (univ : Finset (Fin k)).erase j, f i) =
      ∑ i ∈ (univ : Finset (Fin k)).erase j, g i := by
    apply sum_congr rfl
    intro i hi
    have ne := (mem_erase.mp hi).1
    have ne' : j.val ≠ i.val := fun h => ne (Fin.ext h.symm)
    simp [f,g,advance,Vector.getElem_set_ne _ _ ne']
  rw [he]
  simp only [f,g,advance,Vector.getElem_set_self]
  omega

def finished (P : Plan k n) (j : ℕ) (C : Vector ℕ k) :=
  ∀ i : Fin k, i.val < j → C[i.val] = P.stop i

/-- Each iteration increments one cursor, or advances to the next key.
The fuel bounds this combined progress and is zero only after all work. -/
def drive (P : Plan k n) (key : α → Fin k) :
    ℕ → ℕ → Vector ℕ k → (ℕ → α) → Vector ℕ k × (ℕ → α) × ℕ
  | 0, _, C, A => (C,A,0)
  | fuel+1, j, C, A =>
    if h : j < k then
      let i : Fin k := ⟨j,h⟩
      if C[j] < P.stop i then
        let z := cycle key C A i
        let r := drive P key fuel j z.1 z.2
        (r.1,r.2.1,r.2.2+1)
      else drive P key fuel (j+1) C A
    else (C,A,0)

theorem drive_spec (P : Plan k n) (key : α → Fin k) (f j : ℕ) (C : Vector ℕ k)
    (A : ℕ → α) (h : Inv P key C A) (pre : finished P j C)
    (budget : deficit P C + (k-j) ≤ f) :
    let r := drive P key f j C A
    Inv P key r.1 r.2.1 ∧ finished P k r.1 ∧
      Permutes n A r.2.1 ∧ r.2.2 ≤ deficit P C := by
  induction f generalizing j C A with
  | zero =>
    have e : k ≤ j := by omega
    exact ⟨h,fun i hi => pre i (hi.trans_le e),
      ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩, Nat.zero_le _⟩
  | succ f ih =>
    rw [drive]
    by_cases hj : j < k
    · simp only [dif_pos hj]
      let i : Fin k := ⟨j,hj⟩
      by_cases hi : C[j] < P.stop i
      · rw [if_pos hi]
        let z := cycle key C A i
        have h₁ : Inv P key z.1 z.2 := cycle_inv h i hi
        have h₂ : Permutes n A z.2 := cycle_perm h i hi
        have still : finished P j z.1 := by
          intro l hl
          let b := key (A C[j])
          have room : C[b.val] < P.stop b := cursor_room h i hi
          have bne : b.val ≠ l.val := by
            intro eq
            have adj : b = l := Fin.ext eq
            subst l
            exact room.ne (pre b hl)
          change (advance C b)[l.val] = _
          simpa [advance,Vector.getElem_set_ne _ _ bne] using pre l hl
        have drop : deficit P C = deficit P z.1 + 1 :=
          advanced_deficit P C (key (A C[j])) (cursor_room h i hi)
        obtain ⟨r₁,r₂,r₃,r₄⟩ := ih j z.1 z.2 h₁ still (by omega)
        exact ⟨r₁,r₂,h₂.trans r₃,by change (drive P key f j z.1 z.2).2.2 + 1 ≤ _; omega⟩
      · rw [if_neg hi]
        have done : finished P (j+1) C := by
          intro l hl
          by_cases eq : l.val = j
          · have e : l = i := Fin.ext eq
            subst l
            exact le_antisymm (h.1 i).2 (le_of_not_gt hi)
          · exact pre l (by omega)
        exact ih (j+1) _ _ h done (by omega)
    · rw [dif_neg hj]
      exact ⟨h,fun i hi => pre i (by omega),
        ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩,Nat.zero_le _⟩

end CLRS.Linear.Count
