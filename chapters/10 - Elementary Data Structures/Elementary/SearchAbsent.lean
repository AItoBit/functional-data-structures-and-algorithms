import Elementary.SearchLayout

/-! Compact-list search for missing keys. Its work can exceed the work of
searching for the greatest smaller key by at most one loop iteration. -/
namespace CLRS.Elementary.CompactSearch

variable {α : Type*} [LinearOrder α] {n : ℕ}

theorem execute_stops (A : Compact α n) (query : α) (js : List (Fin n))
    (p : Option (Fin n)) (ready : ∀ i, p = some i → ¬ A.key i < query) :
    execute A query js p = (p, 0) := by
  cases js with
  | nil => rfl
  | cons j js =>
    cases p with
    | none => rfl
    | some i => simp [execute, ready i rfl]

theorem finish_missing (A : Compact α n) (query : α) (p : Option (Fin n))
    (missing : ∀ i, A.key i ≠ query) : finish A query p = none := by
  cases p <;> simp [finish, missing]

private theorem key_injective {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e) :
    Function.Injective A.key := by
  intro i j h
  have r : e.symm i = e.symm j := layout.increasing.injective (by simpa using h)
  simpa using congrArg e r

private theorem next_stops {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (q : Fin n) (query : α)
    (maximal : ∀ i, A.key i < query → A.key i ≤ A.key (e q)) :
    ∀ i, A.next (e q) = some i → ¬ A.key i < query := by
  intro i hi h
  rw [layout.next] at hi
  by_cases bound : q.val+1 < n
  · have eq : e ⟨q.val+1, bound⟩ = i := by
      simpa [address, bound] using hi
    have grow : A.key (e q) < A.key (e ⟨q.val+1,bound⟩) :=
      layout.increasing (show q.val < q.val+1 from Nat.lt_succ_self _)
    exact (not_le_of_gt (eq ▸ grow)) (maximal i h)
  · simp [address, bound] at hi

theorem absent_iterations_bound {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (q : Fin n) (query : α)
    (missing : ∀ i, A.key i ≠ query) (below : A.key (e q) < query)
    (maximal : ∀ i, A.key i < query → A.key i ≤ A.key (e q))
    (js : List (Fin n)) (p : Option (Fin n)) :
    (execute A query js p).2 ≤ (execute A (A.key (e q)) js p).2 + 1 := by
  have cut (j : Fin n) : A.key j ≤ query ↔ A.key j ≤ A.key (e q) :=
    ⟨fun h => maximal j (lt_of_le_of_ne h (missing j)), fun h => h.trans below.le⟩
  have atNext (draws : List (Fin n)) :
      execute A query draws (A.next (e q)) = (A.next (e q), 0) :=
    execute_stops A query draws _ (next_stops layout q query maximal)
  induction js generalizing p with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    cases p with
    | none => exact Nat.zero_le _
    | some i =>
      by_cases under : A.key i < A.key (e q)
      · simp only [execute, if_pos under, if_pos (under.trans below), cut]
        let z := if A.key i < A.key j ∧ A.key j ≤ A.key (e q) then j else i
        change (if A.key z = query then (some z, 1)
          else let tail := execute A query js (A.next z); (tail.1, tail.2 + 1)).2 ≤
          (if A.key z = A.key (e q) then (some z, 1)
          else let tail := execute A (A.key (e q)) js (A.next z); (tail.1, tail.2 + 1)).2 + 1
        by_cases hit : A.key z = A.key (e q)
        · have hz := key_injective layout hit
          simp [missing, hit, hz, atNext]
        · simpa only [missing, hit, if_false, Nat.add_assoc] using
            Nat.succ_le_succ (ih (A.next z))
      · by_cases eq : A.key i = A.key (e q)
        · have i_eq := key_injective layout eq
          subst i
          have noJump : ¬ (A.key (e q) < A.key j ∧ A.key j ≤ query) := by
            intro ⟨gt, cap⟩
            exact (not_le_of_gt gt) ((cut j).mp cap)
          simp [execute, below, noJump, missing, atNext]
        · have over : A.key (e q) < A.key i :=
            lt_of_le_of_ne (le_of_not_gt under) (Ne.symm eq)
          have absent : ¬ A.key i < query := fun h => (not_le_of_gt over) (maximal i h)
          simp [execute, under, absent]

/-- With enough draws, the final test returns exactly the searched-for key,
whether or not the key occurs. Distinctness gives the unique address. -/
theorem execute_result {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (query : α) (js : List (Fin n)) (fuel : n ≤ js.length) (i : Fin n) :
    finish A query (execute A query js A.first).1 = some i ↔ A.key i = query := by
  by_cases found : ∃ j, A.key j = query
  · obtain ⟨j, rfl⟩ := found
    have result : finish A (A.key j) (execute A (A.key j) js A.first).1 = some j := by
      simpa using execute_finds layout (e.symm j) js fuel
    rw [result, Option.some.injEq, (key_injective layout).eq_iff, eq_comm]
  · have missing (j : Fin n) : A.key j ≠ query := fun h => found ⟨j, h⟩
    rw [finish_missing A query _ missing]
    simp [missing]

private theorem mean_zero_of_no_smaller (A : Compact α n) (query : α)
    (noneSmaller : ∀ i, ¬ A.key i < query) :
    (physicalMass n n (fun js => (execute A query js A.first).2):ℚ)/(n:ℚ)^n = 0 := by
  have massZero : physicalMass n n (fun js => (execute A query js A.first).2) =
      physicalMass n n (fun _ => 0) := by
    apply physicalMass_congr
    intro js _
    rw [execute_stops A query js A.first (fun i _ => noneSmaller i)]
  rw [massZero, physicalMass_const]
  simp

/-- Uniformly over present and absent query values, independent uniform
physical draws require at most four times the integer square root of the
list length in expected loop iterations. -/
theorem physical_mean_sqrt_any {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (query : α) :
    (physicalMass n n (fun js => (execute A query js A.first).2):ℚ)/(n:ℚ)^n ≤
      4*(n.sqrt:ℚ) := by
  by_cases found : ∃ j, A.key j = query
  · obtain ⟨j, rfl⟩ := found
    have present := physical_mean_sqrt layout (e.symm j)
    simp only [Equiv.apply_symm_apply] at present
    have nn : (0:ℚ) ≤ n.sqrt := by positivity
    linarith
  · have missing (j : Fin n) : A.key j ≠ query := fun h => found ⟨j,h⟩
    by_cases smaller : ∃ j, A.key j < query
    · obtain ⟨j, hj⟩ := smaller
      let S : Finset (Fin n) := Finset.univ.filter fun q => A.key (e q) < query
      have chosen : e.symm j ∈ S := by simpa [S] using hj
      let q := S.max' ⟨e.symm j, chosen⟩
      have below : A.key (e q) < query := by
        have hq : q ∈ S := Finset.max'_mem S _
        simpa [S] using hq
      have top (i : Fin n) (hi : A.key i < query) : A.key i ≤ A.key (e q) := by
        have hm : e.symm i ∈ S := by simpa [S] using hi
        have hle : e.symm i ≤ q := S.le_max' _ hm
        have keyLe := layout.increasing.monotone hle
        simpa using keyLe
      have positive : 0 < n := Nat.zero_lt_of_lt q.isLt
      have bound := physical_mean_le_add positive n 1
        (fun js => (execute A query js A.first).2)
        (fun js => (execute A (A.key (e q)) js A.first).2)
        (fun js _ => absent_iterations_bound layout q query missing below top js A.first)
      have present := physical_mean_sqrt layout q
      have extra : (1:ℚ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr positive
      simp only [Nat.cast_one] at bound
      linarith
    · rw [mean_zero_of_no_smaller A query (fun j h => smaller ⟨j,h⟩)]
      positivity


end CLRS.Elementary.CompactSearch
