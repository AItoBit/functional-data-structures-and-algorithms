import Elementary.Objects

namespace CLRS.Elementary.Objects

variable {α : Type*}

def swap (a b p : ℕ) := if p = a then b else if p = b then a else p

@[simp] theorem swap_left (a b : ℕ) : swap a b a = b := by simp [swap]
@[simp] theorem swap_right (a b : ℕ) : swap a b b = a := by
  by_cases h : a = b <;> simp_all [swap]

theorem swap_other {a b p : ℕ} (h₁ : p ≠ a) (h₂ : p ≠ b) : swap a b p = p := by
  simp [swap, h₁, h₂]

@[simp] theorem swap_swap (a b p : ℕ) : swap a b (swap a b p) = p := by
  by_cases h₁ : p = a
  · subst p
    simp
  by_cases h₂ : p = b
  · subst p
    simp
  simp [swap_other h₁ h₂]

theorem swap_injective (a b : ℕ) : Function.Injective (swap a b) := by
  intro p q eq
  have := congrArg (swap a b) eq
  simpa using this

@[simp] theorem swap_map_swap (a b : ℕ) (p : Address) :
    (p.map (swap a b)).map (swap a b) = p := by cases p <;> simp

/-- Mathematical effect of swapping two records, including inbound references. -/
def rename (m : Columns α) (a b : ℕ) : Columns α :=
  ⟨fun i => m.key (swap a b i),
    fun i => (m.next (swap a b i)).map (swap a b),
    fun i => (m.prev (swap a b i)).map (swap a b)⟩

@[simp] theorem rename_key (m : Columns α) (a b i : ℕ) :
    (rename m a b).key (swap a b i) = m.key i := by simp [rename]

@[simp] theorem rename_next (m : Columns α) (a b i : ℕ) :
    (rename m a b).next (swap a b i) = (m.next i).map (swap a b) := by simp [rename]

@[simp] theorem rename_prev (m : Columns α) (a b i : ℕ) :
    (rename m a b).prev (swap a b i) = (m.prev i).map (swap a b) := by simp [rename]

/-- Every stored next link has its matching prev link, and conversely. This
holds for the union of the live and free doubly linked chains. -/
def PairedLinks (m : Columns α) : Prop :=
  ∀ i j, m.next i = some j ↔ m.prev j = some i

theorem rename_paired {m : Columns α} (h : PairedLinks m) (a b : ℕ) :
    PairedLinks (rename m a b) := by
  intro i j
  have next : (rename m a b).next i = some j ↔ m.next (swap a b i) = some (swap a b j) := by
    constructor
    · intro e
      have := congrArg (Option.map (swap a b)) e
      simpa [rename] using this
    · intro e
      simp [rename, e]
  have prev : (rename m a b).prev j = some i ↔ m.prev (swap a b j) = some (swap a b i) := by
    constructor
    · intro e
      have := congrArg (Option.map (swap a b)) e
      simpa [rename] using this
    · intro e
      simp [rename, e]
  rw [next, prev, h]

def affected (m : Columns α) (a b : ℕ) : List Address :=
  [some a, some b, m.prev a, m.next a, m.prev b, m.next b]

theorem affected_length (m : Columns α) (a b : ℕ) : (affected m a b).length = 6 := rfl

theorem unchanged {m : Columns α} (h : PairedLinks m) {a b p : ℕ}
    (outside : some p ∉ affected m a b) :
    (rename m a b).read p = m.read p := by
  simp only [affected, List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨na, nb, npa, nna, npb, nnb⟩ := outside
  have s : swap a b p = p := swap_other (by simpa using na) (by simpa using nb)
  have noNext : ∀ i, m.next p = some i → i ≠ a ∧ i ≠ b := by
    intro i e
    constructor
    · intro eq
      exact npa ((h p a).mp (by simpa [eq] using e)).symm
    · intro eq
      exact npb ((h p b).mp (by simpa [eq] using e)).symm
  have noPrev : ∀ i, m.prev p = some i → i ≠ a ∧ i ≠ b := by
    intro i e
    constructor
    · intro eq
      exact nna ((h a p).mpr (by simpa [eq] using e)).symm
    · intro eq
      exact nnb ((h b p).mpr (by simpa [eq] using e)).symm
  have stable (link : Address) (hr : ∀ i, link = some i → i ≠ a ∧ i ≠ b) :
      link.map (swap a b) = link := by
    cases link with
    | none => rfl
    | some i =>
      obtain ⟨ha,hb⟩ := hr i rfl
      simp [swap_other ha hb]
  simp [Columns.read, rename, s, stable _ noNext, stable _ noPrev]

def writeRecord (m : Columns α) (a : ℕ) (v : Fields α) : Columns α :=
  ⟨fun i => if i = a then v.key else m.key i,
    fun i => if i = a then v.next else m.next i,
    fun i => if i = a then v.prev else m.prev i⟩

theorem read_write (m : Columns α) (a i : ℕ) (v : Fields α) :
    (writeRecord m a v).read i = if i = a then v else m.read i := by
  by_cases h : i = a <;> simp [h, Columns.read, writeRecord]

theorem columns_ext (m m' : Columns α) (h : ∀ i, m.read i = m'.read i) : m = m' := by
  cases m with
  | mk key next prev =>
    cases m' with
    | mk key' next' prev' =>
      have keyEq := funext fun i => congrArg Fields.key (h i)
      have nextEq := funext fun i => congrArg Fields.next (h i)
      have prevEq := funext fun i => congrArg Fields.prev (h i)
      simp [Columns.read] at keyEq nextEq prevEq
      congr

def applyWrites (values : Columns α) (ps : List Address) (m : Columns α) : Columns α :=
  ps.foldl (fun s p => match p with
    | none => s
    | some i => writeRecord s i (values.read i)) m

theorem applyWrites_read (values : Columns α) (ps : List Address) (m : Columns α) (i : ℕ) :
    (applyWrites values ps m).read i =
      if some i ∈ ps then values.read i else m.read i := by
  induction ps generalizing m with
  | nil => simp [applyWrites]
  | cons p ps ih =>
    cases p with
    | none =>
      simpa [applyWrites] using ih m
    | some p =>
      rw [show applyWrites values (some p :: ps) m =
          applyWrites values ps (writeRecord m p (values.read p)) from rfl, ih, read_write]
      by_cases hp : i = p <;> by_cases hs : some i ∈ ps <;> simp [hp, hs]

/-- Read the two moved records and their neighbors before issuing at most six
record writes. Repeated addresses are allowed and write the same record. -/
def swapRecords (m : Columns α) (a b : ℕ) : Columns α :=
  applyWrites (rename m a b) (affected m a b) m

theorem swapRecords_equiv {m : Columns α} (h : PairedLinks m) (a b : ℕ) :
    swapRecords m a b = rename m a b := by
  apply columns_ext
  intro i
  rw [swapRecords, applyWrites_read]
  by_cases hs : some i ∈ affected m a b
  · simp [hs]
  · simp [hs, unchanged h hs]

end CLRS.Elementary.Objects
