import HashTables.OpenAddress

/-! Operational equalities for analyzing an insertion-only table. -/
namespace CLRS.HashTables.OpenAddress

variable {m : ℕ} {α : Type*} [DecidableEq α]

/-- With no tombstones and no matching key, lookup and insertion scan the
same prefix, including the first empty slot. -/
theorem miss_insertion_cost (T : Table m α) (k : α) (path : List (Fin m))
    (noDeleted : ∀ i, T i ≠ .deleted) (absent : ∀ i, T i ≠ .key k) :
    (lookup T k path).2 = (findVacancy T path).2 := by
  induction path with
  | nil => rfl
  | cons i path ih =>
    cases h : T i with
    | empty => simp [lookup, findVacancy, Reusable, h]
    | deleted => exact (noDeleted i h).elim
    | key x =>
      have neq := absent i
      rw [h] at neq
      simp only [lookup, findVacancy, Reusable, h, reduceCtorEq, false_implies, if_false]
      rw [if_neg neq]
      cases a : lookup T k path
      cases b : findVacancy T path
      simpa only [a, b] using congrArg (· + 1) ih

/-- A new key occupies the first reusable position on its schedule.
Every earlier record differs from the key and remains unchanged. -/
theorem lookup_new_cost (T : Table m α) (k : α) (path : List (Fin m)) (j : Fin m) (cost : ℕ)
    (absent : ∀ i, T i ≠ .key k) (h : findVacancy T path = (some j, cost)) :
    lookup (Function.update T j (.key k)) k path = (some j, cost) := by
  induction path generalizing cost with
  | nil => simp [findVacancy] at h
  | cons i path ih =>
    by_cases q : Reusable (T i)
    · simp [findVacancy, q] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [lookup]
    · have hnot : T i ≠ .empty := by
        intro he
        exact q (by simp [he, Reusable])
      rcases eq : findVacancy T path with ⟨found, c⟩
      simp [findVacancy, q, eq] at h
      obtain ⟨rfl,rfl⟩ := h
      have vacancy := (findVacancy_spec T path j (by rw [eq])).2
      have distinct : i ≠ j := by
        intro e
        subst i
        exact q vacancy
      simp [lookup, Function.update_of_ne distinct, hnot, absent, ih c eq]

theorem search_after_insert (probes : Schedule m α) (T U : Table m α) (k : α)
    (j : Fin m) (cost : ℕ) (absent : ∀ i, T i ≠ .key k)
    (ok : insert probes T k = (some (j,U), cost)) :
    search probes U k = (some j,cost) := by
  rcases eq : findVacancy T (probes k) with ⟨found,c⟩
  cases found with
  | none => simp [insert, eq] at ok
  | some p =>
    simp [insert, eq] at ok
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
    exact lookup_new_cost T k (probes k) _ _ absent eq

theorem lookup_hit_stable {T U : Table m α} {k : α} {path : List (Fin m)}
    (keep : ∀ i, T i ≠ .empty → U i ≠ .empty)
    (same : ∀ i, T i = .key k ↔ U i = .key k)
    {j : Fin m} {cost : ℕ} (hit : lookup T k path = (some j, cost)) :
    lookup U k path = (some j, cost) := by
  induction path generalizing cost with
  | nil => simp [lookup] at hit
  | cons i rest ih =>
    by_cases he : T i = .empty
    · simp [lookup, he] at hit
    · by_cases hk : T i = .key k
      · simp [lookup, he, hk] at hit
        obtain ⟨rfl,rfl⟩ := hit
        simp [lookup, keep i he, (same i).mp hk]
      · rcases eq : lookup T k rest with ⟨found,c⟩
        simp [lookup, he, hk, eq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        have hne : U i ≠ .key k := fun h => hk ((same i).mpr h)
        simp [lookup, keep i he, hne, ih eq]

/-- An insertion at a reusable record cannot change a distinct key's
existing hit or its probe count, including through tombstones. -/
theorem search_hit_after_other_insert (probes : Schedule m α) (T U : Table m α)
    (k x : α) (i j : Fin m) (r cost : ℕ) (distinct : x ≠ k)
    (put : insert probes T x = (some (i,U), r))
    (hit : search probes T k = (some j,cost)) :
    search probes U k = (some j,cost) := by
  rcases eq : findVacancy T (probes x) with ⟨found,c⟩
  cases found with
  | none => simp [insert, eq] at put
  | some q =>
    simp [insert, eq] at put
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := put
    apply lookup_hit_stable (fun p hp => update_nonempty (by simp) p hp) _ hit
    intro p
    by_cases hp : p = q
    · subst p
      have vac := (findVacancy_spec T (probes x) q (by rw [eq])).2
      have ne : T q ≠ .key k := fun e => by simp [e, Reusable] at vac
      simp [ne, distinct]
    · simp [Function.update_of_ne hp]

end CLRS.HashTables.OpenAddress
