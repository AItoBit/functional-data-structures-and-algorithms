import VEB.TreeErase
import VEB.Variants

namespace CLRS.VEB.Variants

open VanEmdeBoas

def Consistent (s : Indexed α) : Prop :=
  s.payload.size = 2^s.width ∧ Valid s.width s.keys ∧
    ∀ x, Key s.width s.keys x ↔ member s x = true

theorem empty_consistent (w : ℕ) : Consistent (empty (α:=α) w) := by
  refine ⟨by simp [empty,Preliminary.empty],valid_empty w,?_⟩
  intro x
  simp [empty,Preliminary.empty,member,Preliminary.member,Preliminary.values,key_empty]
  split <;> rfl

theorem insert_payload_cell (s : Indexed α) (x y : ℕ) (p : α) (hb : x < s.payload.size) :
    Preliminary.values (insert s x p).payload y =
      if y = x then p :: Preliminary.values s.payload x else Preliminary.values s.payload y := by
  by_cases h : y = x
  · subst y
    simpa using inserted_payload s x p hb
  · simpa [insert,h,hb] using Preliminary.values_other s.payload x y p (Ne.symm h)

theorem erase_payload_cell (s : Indexed α) (x y : ℕ) :
    Preliminary.values (eraseOne s x).payload y =
      if y = x then (Preliminary.values s.payload x).drop 1 else Preliminary.values s.payload y := by
  have large (hb : s.payload.size ≤ x) : Preliminary.values s.payload x = [] := by
    simp [Preliminary.values,Array.getElem?_eq_none hb]
  cases h : Preliminary.values s.payload x with
  | nil =>
    simp [eraseOne,h]
    split
    · rename_i eq
      simp [eq,h]
    · rfl
  | cons p tail =>
    have hb : x < s.payload.size := by
      by_contra! h'
      simp [large h'] at h
    cases tail <;>
      by_cases e : y = x
    · subst y
      simp [eraseOne,h,Preliminary.values_erase, hb]
    · simp only [eraseOne,h,if_neg e]
      simp [Preliminary.values,Preliminary.eraseOne,Ne.symm e]
    · subst y
      simp [eraseOne,h,Preliminary.values_erase, hb]
    · simp only [eraseOne,h,if_neg e]
      simp [Preliminary.values,Preliminary.eraseOne,Ne.symm e]

theorem insert_consistent (s : Indexed α) (x : ℕ) (p : α) (v : Consistent s) :
    Consistent (insert s x p) := by
  obtain ⟨b,old,link⟩ := v
  by_cases hb : x < s.payload.size
  · have into : x < 2^s.width := b ▸ hb
    have sameWidth : (insert s x p).width = s.width := by simp [insert,hb]
    have m (y : ℕ) : member (insert s x p) y = (if y = x then true else member s y) := by
      unfold member Preliminary.member
      rw [insert_payload_cell s x y p hb]
      split <;> rfl
    have k : Valid (insert s x p).width (insert s x p).keys ∧
        ∀ y, Key (insert s x p).width (insert s x p).keys y ↔ y = x ∨ Key s.width s.keys y := by
      rw [sameWidth]
      by_cases seen : member s x = true
      · rw [another_payload_no_new_key s x p hb seen]
        exact ⟨old,fun y => ⟨.inr,fun h => h.elim (fun h => h ▸ (link x).mpr seen) id⟩⟩
      · have fresh : ¬Key s.width s.keys x := fun h => seen ((link x).mp h)
        simpa [insert,hb,seen] using insert_correct s.width s.keys x old into fresh
    refine ⟨?_,k.1,?_⟩
    · simpa [insert,hb,Preliminary.insert] using b
    · intro y
      rw [k.2,m,link]
      by_cases e : y = x <;> simp [e]
  · simpa [insert,hb] using ⟨b,old,link⟩

theorem eraseOne_consistent (s : Indexed α) (x : ℕ) (v : Consistent s) :
    Consistent (eraseOne s x) := by
  obtain ⟨b,old,link⟩ := v
  cases h : Preliminary.values s.payload x with
  | nil => simpa [eraseOne,h] using ⟨b,old,link⟩
  | cons p ps =>
    have seen : member s x = true := by simp [member,Preliminary.member,h]
    have m (y : ℕ) : member (eraseOne s x) y = (if y = x then !ps.isEmpty else member s y) := by
      unfold member Preliminary.member
      rw [erase_payload_cell]
      split
      · simp [h]
      · rfl
    cases ps with
    | nil =>
      obtain ⟨good,keys⟩ := erase_correct s.width s.keys x old ((link x).mpr seen)
      refine ⟨?_,?_,?_⟩
      · simpa [eraseOne,h,Preliminary.eraseOne] using b
      · simpa [eraseOne,h] using good
      · intro y
        have e : Key (eraseOne s x).width (eraseOne s x).keys y ↔ Key s.width s.keys y ∧ y ≠ x := by
          simpa [eraseOne,h] using keys y
        rw [e,m,link]
        by_cases eq : y = x <;> simp [eq]
    | cons q qs =>
      refine ⟨?_,?_,?_⟩
      · simpa [eraseOne,h,Preliminary.eraseOne] using b
      · simpa [eraseOne,h] using old
      · intro y
        have e : Key (eraseOne s x).width (eraseOne s x).keys y ↔ member s y = true := by
          simpa [eraseOne,h] using link y
        rw [e,m]
        by_cases eq : y = x
        · subst y
          simp [seen]
        · simp [eq]

end CLRS.VEB.Variants
