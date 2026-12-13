import HashTables.ProbeSchedules

namespace CLRS.HashTables.OpenAddress

variable {m : ℕ} {α : Type*}

def scheduleFrom (probe : ℕ → Fin m) : ℕ → ℕ → List (Fin m)
  | 0, _ => []
  | fuel + 1, i => probe i :: scheduleFrom probe fuel (i + 1)

theorem scheduleFrom_eq (probe : ℕ → Fin m) (fuel i : ℕ) :
    scheduleFrom probe fuel i = List.ofFn (fun j : Fin fuel => probe (i + j)) := by
  induction fuel generalizing i with
  | zero => simp [scheduleFrom]
  | succ n ih =>
    rw [scheduleFrom, ih, List.ofFn_succ]
    simp only [Fin.val_zero, add_zero, List.cons.injEq, true_and]
    congr 1
    funext j
    simp [Nat.add_comm, Nat.add_left_comm]

/-- Search computes each next probe only if the previous one did not end
the search. No materialized probe list is required. -/
def lookupLoop [DecidableEq α] (T : Table m α) (k : α) (probe : ℕ → Fin m) :
    ℕ → ℕ → Option (Fin m) × ℕ
  | 0, _ => (none, 0)
  | fuel + 1, i =>
    let j := probe i
    if T j = .empty then (none, 1)
    else if T j = .key k then (some j, 1)
    else let ⟨hit, reads⟩ := lookupLoop T k probe fuel (i + 1); (hit, reads + 1)

def vacancyLoop (T : Table m α) (probe : ℕ → Fin m) :
    ℕ → ℕ → Option (Fin m) × ℕ
  | 0, _ => (none, 0)
  | fuel + 1, i =>
    let j := probe i
    if Reusable (T j) then (some j, 1)
    else let ⟨hit, reads⟩ := vacancyLoop T probe fuel (i + 1); (hit, reads + 1)

theorem lookupLoop_eq [DecidableEq α] (T : Table m α) (k : α)
    (probe : ℕ → Fin m) (fuel i : ℕ) :
    lookupLoop T k probe fuel i = lookup T k (scheduleFrom probe fuel i) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih => simp only [lookupLoop, scheduleFrom, lookup, ih]

theorem vacancyLoop_eq (T : Table m α) (probe : ℕ → Fin m) (fuel i : ℕ) :
    vacancyLoop T probe fuel i = findVacancy T (scheduleFrom probe fuel i) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih => simp only [vacancyLoop, scheduleFrom, findVacancy, ih]

def scheduled (probe : α → ℕ → Fin m) : Schedule m α :=
  fun k => scheduleFrom (probe k) m 0

def searchAt [DecidableEq α] (probe : α → ℕ → Fin m) (T : Table m α) (k : α) :=
  lookupLoop T k (probe k) m 0

def insertAt (probe : α → ℕ → Fin m) (T : Table m α) (k : α) :
    Option (Fin m × Table m α) × ℕ :=
  let (found, reads) := vacancyLoop T (probe k) m 0
  (found.map fun j => (j, Function.update T j (.key k)), reads)

def deleteAt [DecidableEq α] (probe : α → ℕ → Fin m) (T : Table m α) (k : α) :
    Table m α × ℕ :=
  let (found, reads) := searchAt probe T k
  (found.elim T fun j => Function.update T j .deleted, reads)

theorem searchAt_eq [DecidableEq α] (probe : α → ℕ → Fin m) (T : Table m α) (k : α) :
    searchAt probe T k = search (scheduled probe) T k := lookupLoop_eq ..

theorem insertAt_eq (probe : α → ℕ → Fin m) (T : Table m α) (k : α) :
    insertAt probe T k = insert (scheduled probe) T k := by
  simp only [insertAt, insert, vacancyLoop_eq, scheduled]

theorem deleteAt_eq [DecidableEq α] (probe : α → ℕ → Fin m) (T : Table m α) (k : α) :
    deleteAt probe T k = delete (scheduled probe) T k := by
  simp only [deleteAt, delete, searchAt_eq]

theorem scheduled_double (hm : 0 < m) (offset step : α → ℕ) :
    scheduled (fun k i => ⟨doubleProbe m (offset k) (step k) i, Nat.mod_lt _ hm⟩) =
      doubleSchedule hm offset step := by
  funext k
  simp only [scheduled, scheduleFrom_eq, doubleSchedule, zero_add]

theorem scheduled_quadratic (r : ℕ) (offset : α → ℕ) :
    scheduled (fun k i =>
      ⟨(offset k + triangular i) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) =
      quadraticPowerSchedule r offset := by
  funext k
  simp only [scheduled, scheduleFrom_eq, quadraticPowerSchedule, zero_add]

end CLRS.HashTables.OpenAddress
