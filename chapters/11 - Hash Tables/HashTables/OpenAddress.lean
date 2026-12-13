import Mathlib.Data.List.Basic

/-! Open addressing with a bounded probe schedule. A deleted slot is reusable
for insertion and does not terminate lookup. Reads and writes use a finite
random-access table model. -/
namespace CLRS.HashTables.OpenAddress

inductive Slot (α : Type*) where
  | empty
  | deleted
  | key (value : α)
  deriving DecidableEq, Repr

abbrev Table (m : ℕ) (α : Type*) := Fin m → Slot α
abbrev Schedule (m : ℕ) (α : Type*) := α → List (Fin m)

variable {m : ℕ} {α : Type*}

def empty : Table m α := fun _ => .empty

def Reusable (s : Slot α) : Prop :=
  match s with
  | .key _ => False
  | _ => True

instance (s : Slot α) : Decidable (Reusable s) := by
  cases s <;> simp only [Reusable] <;> infer_instance

/-- A position is reachable if no empty slot precedes its first probe. -/
inductive Reachable (T : Table m α) (j : Fin m) : List (Fin m) → Prop
  | here (rest) : Reachable T j (j :: rest)
  | later {i rest} (occupied : T i ≠ .empty) (reach : Reachable T j rest) :
      Reachable T j (i :: rest)

def Valid (probes : Schedule m α) (T : Table m α) : Prop :=
  ∀ j k, T j = .key k → Reachable T j (probes k)

theorem empty_valid (probes : Schedule m α) : Valid probes empty := by
  intro j k h
  cases h

def findVacancy (T : Table m α) : List (Fin m) → Option (Fin m) × ℕ
  | [] => (none, 0)
  | j :: rest =>
    if Reusable (T j) then (some j, 1)
    else let ⟨slot, reads⟩ := findVacancy T rest; (slot, reads + 1)

def insert (probes : Schedule m α) (T : Table m α) (k : α) :
    Option (Fin m × Table m α) × ℕ :=
  let (found, reads) := findVacancy T (probes k)
  (found.map fun j => (j, Function.update T j (.key k)), reads)

def lookup [DecidableEq α] (T : Table m α) (k : α) : List (Fin m) → Option (Fin m) × ℕ
  | [] => (none, 0)
  | j :: rest =>
    if T j = .empty then (none, 1)
    else if T j = .key k then (some j, 1)
    else let ⟨slot, reads⟩ := lookup T k rest; (slot, reads + 1)

def search [DecidableEq α] (probes : Schedule m α) (T : Table m α) (k : α) :=
  lookup T k (probes k)

def delete [DecidableEq α] (probes : Schedule m α) (T : Table m α) (k : α) :
    Table m α × ℕ :=
  let (found, reads) := search probes T k
  (found.elim T fun j => Function.update T j .deleted, reads)

theorem Reachable.mono {T U : Table m α} {j : Fin m} {path : List (Fin m)}
    (h : Reachable T j path) (hne : ∀ i, T i ≠ .empty → U i ≠ .empty) :
    Reachable U j path := by
  induction h with
  | here rest => exact .here rest
  | later hi _ ih => exact .later (hne _ hi) ih

theorem update_nonempty {T : Table m α} {j : Fin m} {s : Slot α}
    (hs : s ≠ .empty) (i : Fin m) (hi : T i ≠ .empty) :
    Function.update T j s i ≠ .empty := by
  by_cases e : i = j
  · subst i
    simpa using hs
  · simpa [Function.update_of_ne e] using hi

theorem findVacancy_spec (T : Table m α) (path : List (Fin m)) (j : Fin m)
    (h : (findVacancy T path).1 = some j) : Reachable T j path ∧ Reusable (T j) := by
  induction path with
  | nil => simp [findVacancy] at h
  | cons i rest ih =>
    by_cases q : Reusable (T i)
    · simp [findVacancy, q] at h
      subst i
      exact ⟨.here rest, q⟩
    · simp [findVacancy, q] at h
      have ne : T i ≠ .empty := fun e => q (by simp [e, Reusable])
      obtain ⟨hr, hv⟩ := ih h
      exact ⟨.later ne hr, hv⟩

theorem findVacancy_none (T : Table m α) (path : List (Fin m)) :
    (findVacancy T path).1 = none ↔ ∀ i ∈ path, ¬ Reusable (T i) := by
  induction path with
  | nil => simp [findVacancy]
  | cons i rest ih =>
    by_cases q : Reusable (T i)
    · simp [findVacancy, q]
    · simp [findVacancy, q, ih]

theorem insert_overflow (probes : Schedule m α) (T : Table m α) (k : α)
    (complete : ∀ i, i ∈ probes k) :
    (insert probes T k).1 = none ↔ ∀ i, ∃ z, T i = .key z := by
  simp only [insert, Option.map_eq_none_iff, findVacancy_none]
  constructor
  · intro h i
    have hi := h i (complete i)
    cases e : T i with
    | empty => exact (hi (by simp [Reusable, e])).elim
    | deleted => exact (hi (by simp [Reusable, e])).elim
    | key z => exact ⟨z, rfl⟩
  · intro h i _
    obtain ⟨z, hz⟩ := h i
    simp [hz, Reusable]

theorem insert_valid (probes : Schedule m α) (T : Table m α) (k : α)
    (hT : Valid probes T) (j : Fin m) (U : Table m α)
    (h : (insert probes T k).1 = some (j,U)) :
    Valid probes U ∧ U j = .key k ∧ Reusable (T j)
      ∧ (∀ i, i ≠ j → U i = T i) := by
  cases e : (findVacancy T (probes k)).1 with
  | none => simp [insert, e] at h
  | some p =>
    simp [insert, e] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨reach, available⟩ := findVacancy_spec T _ p e
    have nonempty := update_nonempty (T := T) (j := p) (s := .key k) (by simp)
    refine ⟨?_, by simp, available, fun i hi => Function.update_of_ne hi ..⟩
    intro i z hz
    by_cases e : i = p
    · subst i
      have hk : k = z := by simpa using hz
      subst z
      exact reach.mono nonempty
    · rw [Function.update_of_ne e] at hz
      exact (hT i z hz).mono nonempty

theorem lookup_sound [DecidableEq α] (T : Table m α) (k : α)
    (path : List (Fin m)) (j : Fin m) (h : (lookup T k path).1 = some j) :
    T j = .key k := by
  induction path with
  | nil => simp [lookup] at h
  | cons i rest ih =>
    by_cases he : T i = .empty
    · simp [lookup, he] at h
    · by_cases hk : T i = .key k
      · simp [lookup, he, hk] at h
        subst i
        exact hk
      · exact ih (by simpa [lookup, he, hk] using h)

theorem lookup_reachable [DecidableEq α] (T : Table m α) (k : α)
    (j : Fin m) (path : List (Fin m)) (hk : T j = .key k)
    (reach : Reachable T j path) : (lookup T k path).1.isSome := by
  induction reach with
  | here rest => simp [lookup, hk]
  | @later i rest hne hr ih =>
    by_cases h : T i = .key k <;> simp_all [lookup]

theorem search_correct [DecidableEq α] (probes : Schedule m α) (T : Table m α)
    (valid : Valid probes T) (k : α) :
    (search probes T k).1.isSome ↔ ∃ j, T j = .key k := by
  constructor
  · intro h
    cases e : (search probes T k).1 with
    | none => simp [e] at h
    | some j => exact ⟨j, lookup_sound T k _ j e⟩
  · rintro ⟨j,hj⟩
    exact lookup_reachable T k j _ hj (valid j k hj)

theorem delete_valid [DecidableEq α] (probes : Schedule m α) (T : Table m α)
    (valid : Valid probes T) (k : α) : Valid probes (delete probes T k).1 := by
  cases e : (search probes T k).1 with
  | none => simpa [delete, e] using valid
  | some j =>
    simp only [delete, e, Option.elim_some]
    intro i z hi
    by_cases q : i = j
    · subst i
      simp at hi
    · rw [Function.update_of_ne q] at hi
      exact (valid i z hi).mono (update_nonempty (by simp))

theorem delete_transition [DecidableEq α] (probes : Schedule m α) (T : Table m α)
    (k : α) (j : Fin m) (h : (search probes T k).1 = some j) :
    T j = .key k ∧ (delete probes T k).1 j = .deleted
      ∧ (∀ i, i ≠ j → (delete probes T k).1 i = T i) := by
  refine ⟨lookup_sound T k _ j h, by simp [delete, h], ?_⟩
  intro i hi
  simp [delete, h, Function.update_of_ne hi]

theorem lookup_reads [DecidableEq α] (T : Table m α) (k : α) (path : List (Fin m)) :
    (lookup T k path).2 ≤ path.length := by
  induction path with
  | nil => simp [lookup]
  | cons i rest ih =>
    by_cases he : T i = .empty
    · simp [lookup, he]
    · by_cases hk : T i = .key k <;> simp [lookup, he, hk, ih]

theorem lookup_full_miss [DecidableEq α] (T : Table m α) (k : α) (path : List (Fin m))
    (h : ∀ i ∈ path, T i ≠ .empty ∧ T i ≠ .key k) :
    lookup T k path = (none, path.length) := by
  induction path with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨he,hk⟩ := h i (List.mem_cons_self ..)
    rw [lookup, if_neg he, if_neg hk, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

theorem findVacancy_reads (T : Table m α) (path : List (Fin m)) :
    (findVacancy T path).2 ≤ path.length := by
  induction path with
  | nil => simp [findVacancy]
  | cons i rest ih =>
    by_cases h : Reusable (T i) <;> simp [findVacancy, h, ih]

end CLRS.HashTables.OpenAddress
