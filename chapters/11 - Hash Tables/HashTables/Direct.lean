import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card

namespace CLRS.HashTables

namespace Direct

abbrev Table (m : ℕ) (α : Type*) := Fin m → Option α

def empty : Table m α := fun _ => none

def search (t : Table m α) (key : Fin m) : Option α := t key

def insert (t : Table m α) (key : Fin m) (value : α) : Table m α :=
  Function.update t key (some value)

def erase (t : Table m α) (key : Fin m) : Table m α :=
  Function.update t key none

theorem search_empty (key : Fin m) : search (empty : Table m α) key = none := rfl

theorem search_insert (t : Table m α) (key : Fin m) (value : α) :
    search (insert t key value) key = some value := Function.update_self ..

theorem search_erase (t : Table m α) (key : Fin m) :
    search (erase t key) key = none := Function.update_self ..

theorem insert_frame (t : Table m α) (key other : Fin m) (h : other ≠ key) (value : α) :
    search (insert t key value) other = search t other := Function.update_of_ne h _ _

theorem erase_frame (t : Table m α) (key other : Fin m) (h : other ≠ key) :
    search (erase t key) other = search t other := Function.update_of_ne h _ _

def scan (t : Table m α) : ℕ → Option (Fin m) × ℕ
  | 0 => (none, 0)
  | n+1 =>
    if h : n < m then
      if (t ⟨n,h⟩).isSome then (some ⟨n,h⟩, 1)
      else
        let r := scan t n
        (r.1, r.2 + 1)
    else scan t n

theorem scan_spec (t : Table m α) (n : ℕ) (h : n ≤ m) :
    ((scan t n).1 = none ↔ ∀ i : Fin m, i.val < n → t i = none) ∧
    (∀ i : Fin m, (scan t n).1 = some i →
      i.val < n ∧ (t i).isSome ∧ ∀ j : Fin m, j.val < n → (t j).isSome → j ≤ i) ∧
    (scan t n).2 ≤ n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have hn : n < m := by omega
    obtain ⟨hnone, hmax, hcost⟩ := ih (by omega)
    rw [scan, dif_pos hn]
    split
    · rename_i present
      refine ⟨⟨by simp, ?_⟩, ?_, by omega⟩
      · intro all
        have := all ⟨n, hn⟩ (by simp)
        simp [this] at present
      · intro i hi
        cases hi
        exact ⟨by simp, present, fun j hj _ => by change j.val ≤ n; omega⟩
    · rename_i absent
      have emptyHere : t ⟨n,hn⟩ = none := by cases ht : t ⟨n,hn⟩ <;> simp_all
      refine ⟨?_, ?_, by change (scan t n).2 + 1 ≤ n + 1; omega⟩
      · rw [hnone]
        constructor
        · intro all i hi
          by_cases lt : i.val < n
          · exact all i lt
          · have e : i = ⟨n,hn⟩ := Fin.ext (by change _ = n; omega)
            simpa [e] using emptyHere
        · exact fun all i hi => all i (by omega)
      · intro i hi
        obtain ⟨ib, ip, largest⟩ := hmax i hi
        refine ⟨by omega, ip, fun j jb jp => largest j ?_ jp⟩
        by_contra! contra
        have e : j = ⟨n,hn⟩ := Fin.ext (by change _ = n; omega)
        simp [e, emptyHere] at jp

def maximum (t : Table m α) := scan t m


theorem maximum_spec (t : Table m α) :
    ((maximum t).1 = none ↔ ∀ i, t i = none) ∧
    (∀ i, (maximum t).1 = some i →
      (t i).isSome ∧ ∀ j, (t j).isSome → j ≤ i) ∧
    (maximum t).2 ≤ m := by
  obtain ⟨hnone, hmax, hcost⟩ := scan_spec t m (Nat.le_refl m)
  refine ⟨?_, ?_, hcost⟩
  · exact hnone.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
  · intro i hi
    obtain ⟨_, hp, hg⟩ := hmax i hi
    exact ⟨hp, fun j => hg j j.isLt⟩

theorem scan_empty_exact (n m : ℕ) (h : n ≤ m) :
    scan (empty : Table m α) n = (none,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : n < m := by omega
    simp [scan, ht, empty, ih (by omega)]

theorem maximum_worst (m : ℕ) : (maximum (empty : Table m α)).2 = m := by
  simp [maximum, scan_empty_exact m m (Nat.le_refl m)]

/-- One bit per key in the direct-address key universe. -/
abbrev Bits (m : ℕ) := Fin m → Bool

def bitInsert (s : Bits m) (i : Fin m) : Bits m := Function.update s i true

def bitErase (s : Bits m) (i : Fin m) : Bits m := Function.update s i false

theorem bit_insert_spec (s : Bits m) (i j : Fin m) : bitInsert s i j = true ↔ j = i ∨ s j = true := by
  by_cases h : j = i
  · subst j; simp [bitInsert]
  · simp [bitInsert, h]

theorem bit_erase_spec (s : Bits m) (i j : Fin m) : bitErase s i j = true ↔ j ≠ i ∧ s j = true := by
  by_cases h : j = i
  · subst j; simp [bitErase]
  · simp [bitErase, h]

end Direct
end CLRS.HashTables
