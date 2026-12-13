import HashTables.Direct
import Elementary.LinkedDoubly

namespace CLRS.HashTables.DuplicateDirect

open CLRS.Elementary.Linked

/-- Each bucket header indexes a doubly linked list of object addresses.
The object carries its key so deletion can find the header from the handle. -/
structure Table (m : ℕ) (α : Type*) where
  buckets : Fin m → Doubly
  record : Addr → Option (Fin m × α)

def Valid (s : Table m α) (xs : Fin m → List Addr) :=
  (∀ k, (s.buckets k).Valid (xs k)) ∧
  ∀ k a, (s.record a).map Prod.fst = some k ↔ a ∈ xs k

def search (s : Table m α) (k : Fin m) : Option (Addr × α) :=
  let a := (s.buckets k).head
  if a = 0 then none else (s.record a).map (fun r => (a,r.2))

theorem search_empty (s : Table m α) (xs : Fin m → List Addr) (v : Valid s xs)
    (k : Fin m) : search s k = none ↔ xs k = [] := by
  have hh := (v.1 k).1
  cases h : xs k with
  | nil => simp [search, hh, h, first]
  | cons a rest =>
    have nz : a ≠ 0 := fun eq => (v.1 k).2.2.2.2 (by simp [h, eq])
    have rec := (v.2 k a).mpr (by simp [h])
    cases hr : s.record a with
    | none => simp [hr] at rec
    | some p => simp [search, hh, h, first, nz, hr]

theorem search_sound (s : Table m α) (xs : Fin m → List Addr) (v : Valid s xs)
    (k : Fin m) (a : Addr) (x : α) (h : search s k = some (a,x)) :
    a ∈ xs k ∧ s.record a = some (k,x) := by
  have hh := (v.1 k).1
  cases e : xs k with
  | nil => simp [search, hh, e, first] at h
  | cons b rest =>
    have nz : b ≠ 0 := fun eq => (v.1 k).2.2.2.2 (by simp [e, eq])
    have rec := (v.2 k b).mpr (by simp [e])
    cases hr : s.record b with
    | none => simp [hr] at rec
    | some r =>
      simp [hr] at rec
      simp [search, hh, e, first, nz, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, by rw [← rec]; exact hr⟩

def insert (s : Table m α) (k : Fin m) (a : Addr) (x : α) : Table m α :=
  ⟨Function.update s.buckets k ((s.buckets k).insert a), Function.update s.record a (some (k,x))⟩

def erase (s : Table m α) (a : Addr) : Table m α :=
  match s.record a with
  | none => s
  | some (k, _) =>
      ⟨Function.update s.buckets k ((s.buckets k).delete a), Function.update s.record a none⟩

theorem insert_valid (s : Table m α) (xs : Fin m → List Addr) (v : Valid s xs)
    (k : Fin m) (a : Addr) (x : α) (nz : a ≠ 0) (fresh : s.record a = none) :
    Valid (insert s k a x) (Function.update xs k (a :: xs k)) := by
  have all (j : Fin m) : a ∉ xs j := fun h => by
    have := (v.2 j a).mpr h
    simp [fresh] at this
  constructor
  · intro j
    by_cases h : j = k
    · subst j
      simpa [insert] using doubly_insert (s.buckets k) _ (v.1 k) a nz (all k)
    · simpa [insert, h] using v.1 j
  · intro j b
    by_cases hj : j = k <;> by_cases hb : b = a
    · subst j; subst b; simp [insert]
    · subst j; simp [insert, hb, v.2]
    · subst b; simp [insert, hj, Ne.symm hj, all]
    · simp [insert, hj, hb, v.2]

theorem erase_valid (s : Table m α) (xs : Fin m → List Addr) (v : Valid s xs)
    (k : Fin m) (a : Addr) (x : α) (rec : s.record a = some (k,x))
    (pre post : List Addr) (cut : xs k = pre ++ a :: post) :
    Valid (erase s a) (Function.update xs k (pre ++ post)) := by
  have good := v.1 k
  rw [cut] at good
  have nd := List.nodup_append.mp good.2.2.2.1
  have preNot : a ∉ pre := fun h => nd.2.2 h (by simp)
  have postNot : a ∉ post := (List.nodup_cons.mp nd.2.1).1
  have other (j : Fin m) (h : j ≠ k) : a ∉ xs j := fun hm => by
    have := (v.2 j a).mpr hm
    simp [rec, Ne.symm h] at this
  constructor
  · intro j
    by_cases h : j = k
    · subst j; simpa [erase, rec] using doubly_delete (s.buckets k) a pre post good
    · simpa [erase, rec, h] using v.1 j
  · intro j b
    by_cases hj : j = k <;> by_cases hb : b = a
    · subst j; subst b; simp [erase, rec, preNot, postNot]
    · subst j; simp [erase, rec, hb, v.2, cut]
    · subst b; simp [erase, rec, hj, other j hj]
    · simp [erase, rec, hj, hb, v.2]

end CLRS.HashTables.DuplicateDirect
