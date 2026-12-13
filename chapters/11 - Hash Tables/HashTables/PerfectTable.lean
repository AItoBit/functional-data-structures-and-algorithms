import HashTables.PerfectProbability

namespace CLRS.HashTables.Perfect

variable {α : Type*}

/-- Fill a secondary table. Construction may allocate or rewrite its array.
Lookup accesses the resulting table independently of construction work. -/
def fill (slot : α → ℕ) : List α → Array (Option α) → Array (Option α)
  | [], cells => cells
  | x :: xs, cells => (fill slot xs cells).setIfInBounds (slot x) (some x)

theorem fill_size (slot : α → ℕ) (xs : List α) (cells : Array (Option α)) :
    (fill slot xs cells).size = cells.size := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [fill, ih]

theorem fill_read (slot : α → ℕ) (xs : List α) (cells : Array (Option α)) (x : α)
    (hx : x ∈ xs) (bound : slot x < cells.size)
    (unique : ∀ y ∈ xs, slot y = slot x → y = x) :
    (fill slot xs cells)[slot x]? = some (some x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [fill, Array.getElem?_setIfInBounds, fill_size]
    split
    next eq =>
      have e := unique y (by simp) eq
      simp [e, bound]
    next ne =>
      apply ih (by rcases List.mem_cons.mp hx with rfl | hm; exact (ne rfl).elim; exact hm)
      exact fun z hz => unique z (by simp [hz])

theorem fill_sound (slot : α → ℕ) (xs : List α) (cells : Array (Option α))
    (empty : ∀ i : ℕ, cells[i]?.join = none) (i : ℕ) (x : α)
    (hx : (fill slot xs cells)[i]?.join = some x) : x ∈ xs := by
  induction xs with
  | nil =>
    change cells[i]?.join = some x at hx
    rw [empty i] at hx
    contradiction
  | cons y ys ih =>
    rw [fill, Array.getElem?_setIfInBounds] at hx
    split at hx
    · split at hx <;> simp_all
    · exact List.mem_cons_of_mem _ (ih hx)

structure Secondary (α : Type*) where
  address : α → ℕ
  cells : Array (Option α)

def filteredKeys (keys : List α) (outer : α → ℕ) (i : ℕ) :=
  keys.filter fun x => outer x = i

def secondary (keys : List α) (slot : α → ℕ) : Secondary α :=
  ⟨slot, fill slot keys (Array.replicate (keys.length ^ 2) none)⟩

/-- Allocate the primary array and a square-sized secondary array for each bucket. -/
def build (m : ℕ) (keys : List α) (outer : α → ℕ) (inner : ℕ → α → ℕ) :
    Array (Secondary α) :=
  Array.ofFn fun i : Fin m => secondary (filteredKeys keys outer i) (inner i)

/-- The first access selects a bucket. The second selects a cell of that bucket.
An identity check protects unsuccessful searches against another key at that cell. -/
def search [DecidableEq α] (T : Array (Secondary α)) (outer : α → ℕ) (x : α) : Option α := do
  let row ← T[outer x]?
  let stored ← row.cells[row.address x]?.join
  if stored = x then some stored else none

/-- An operation count for the two array reads in `search`. -/
def probes (T : Array (Secondary α)) (outer : α → ℕ) (x : α) : ℕ :=
  match T[outer x]? with
  | none => 1
  | some _ => 2

theorem probes_bound (T : Array (Secondary α)) (outer : α → ℕ) (x : α) :
    probes T outer x ≤ 2 := by unfold probes; split <;> decide

theorem build_size (m : ℕ) (keys : List α) (outer : α → ℕ) (inner : ℕ → α → ℕ) :
    (build m keys outer inner).size = m := by simp [build]

theorem build_row (m : ℕ) (keys : List α) (outer : α → ℕ) (inner : ℕ → α → ℕ)
    (i : Fin m) : (build m keys outer inner)[i.val]? =
      some (secondary (filteredKeys keys outer i) (inner i)) := by
  simp [build, Array.getElem?_eq_getElem, i.isLt]

theorem secondary_size (keys : List α) (slot : α → ℕ) :
    (secondary keys slot).cells.size = keys.length ^ 2 := by
  simp [secondary, fill_size]

theorem search_finds [DecidableEq α] {m : ℕ} (keys : List α) (outer : α → ℕ) (inner : ℕ → α → ℕ)
    (x : α) (hx : x ∈ keys) (ho : outer x < m)
    (hb : inner (outer x) x < (filteredKeys keys outer (outer x)).length ^ 2)
    (unique : ∀ y ∈ filteredKeys keys outer (outer x),
      inner (outer x) y = inner (outer x) x → y = x) :
    search (build m keys outer inner) outer x = some x := by
  unfold search
  rw [build_row m keys outer inner ⟨outer x, ho⟩]
  change ((fill (inner (outer x)) (filteredKeys keys outer (outer x))
       (Array.replicate ((filteredKeys keys outer (outer x)).length ^ 2) none))[inner (outer x) x]?.join.bind
        (fun z => if z = x then some z else none)) = some x
  rw [fill_read _ _ _ _ (by simp [filteredKeys, hx]) (by simpa using hb) unique]
  simp

theorem search_sound [DecidableEq α] {m : ℕ} (keys : List α) (outer : α → ℕ) (inner : ℕ → α → ℕ) (x y : α)
    (h : search (build m keys outer inner) outer x = some y) : y = x ∧ x ∈ keys := by
  by_cases ho : outer x < m
  · rw [search, build_row m keys outer inner ⟨outer x, ho⟩] at h
    let row := secondary (filteredKeys keys outer (outer x)) (inner (outer x))
    change (row.cells[row.address x]?.join.bind
      fun z => if z = x then some z else none) = some y at h
    cases he : row.cells[row.address x]?.join with
    | none => rw [he] at h; contradiction
    | some z =>
      rw [he] at h
      change (if z = x then some z else none) = some y at h
      split at h
      next eq =>
        have hz : z ∈ filteredKeys keys outer (outer x) := by
          apply fill_sound (inner (outer x)) (filteredKeys keys outer (outer x))
            (Array.replicate ((filteredKeys keys outer (outer x)).length ^ 2) none)
          · intro i
            simp only [Array.getElem?_replicate]
            split <;> rfl
          · exact he
        have ez : z = y := Option.some.inj h
        exact ⟨ez.symm.trans eq, eq ▸ (List.mem_filter.mp hz).1⟩
      next => simp at h
  · unfold search at h
    have e : (build m keys outer inner)[outer x]? = none :=
      Array.getElem?_eq_none (by simpa [build_size] using Nat.le_of_not_gt ho)
    simp [e] at h

def arraySpace (m : ℕ) (T : Array (Secondary α)) : ℕ :=
  ∑ i : Fin m, ((T[i.val]?).map (fun row => row.cells.size)).getD 0

theorem filtered_bucket [DecidableEq α] {m : ℕ} (keys : List α) (nd : keys.Nodup)
    (outer : α → Fin m) (b : Fin m) :
    (filteredKeys keys (fun x => outer x) b).length = (bucket keys.toFinset outer b).card := by
  let row := filteredKeys keys (fun x => outer x) b
  have nr : row.Nodup := nd.filter _
  change row.length = _
  rw [← List.toFinset_card_of_nodup nr]
  congr 1
  ext x
  simp [row, filteredKeys, bucket, Fin.ext_iff]

theorem arraySpace_build [DecidableEq α] {m : ℕ} (keys : List α) (nd : keys.Nodup)
    (outer : α → Fin m) (inner : ℕ → α → ℕ) :
    arraySpace m (build m keys (fun x => outer x) inner) =
      secondarySpace keys.toFinset outer := by
  unfold arraySpace secondarySpace
  apply Finset.sum_congr rfl
  intro b _
  rw [build_row]
  simp [secondary_size, filtered_bucket keys nd outer b]

/-- With positive-size universal families, there is a table with linear space
and at most two lookup probes, answering all present and absent queries. -/
theorem perfectTable_exists [DecidableEq α] {S : ℕ → Type*}
    [∀ m, Fintype (S m)] [∀ m, Nonempty (S m)]
    (keys : List α) (nd : keys.Nodup) (hne : keys ≠ [])
    (f : ∀ m, 0 < m → S m → α → Fin m) (U : ∀ m (hm : 0 < m), Universal (f m hm)) :
    ∃ (T : Array (Secondary α)) (outer : α → ℕ),
      T.size = keys.length ∧ arraySpace keys.length T < 4 * keys.length ∧
      (∀ x, search T outer x = some x ↔ x ∈ keys) ∧
      (∀ x, probes T outer x ≤ 2) := by
  have hk : keys.toFinset.Nonempty := by
    cases keys with
    | nil => exact (hne rfl).elim
    | cons x xs => exact ⟨x, by simp⟩
  let m := keys.toFinset.card
  have hm : m = keys.length := List.toFinset_card_of_nodup nd
  obtain ⟨s, small, localHash⟩ := twoLevel_exists keys.toFinset hk f U
  choose inner bounds inj using localHash
  let outer : α → Fin m := f m (Finset.card_pos.mpr hk) s
  let innerNat : ℕ → α → ℕ := fun i x => if hi : i < m then inner ⟨i, hi⟩ x else 0
  let T := build m keys (fun x => outer x) innerNat
  refine ⟨T, fun x => outer x, (build_size ..).trans hm, ?_, ?_, probes_bound T _⟩
  · rw [← hm, arraySpace_build keys nd outer innerNat]
    exact small
  · intro x
    constructor
    · intro hx
      exact (search_sound keys _ _ x x hx).2
    · intro hx
      have hi := (outer x).isLt
      have hx' : x ∈ bucket keys.toFinset outer (outer x) := by simp [bucket, hx]
      have equal := filtered_bucket keys nd outer (outer x)
      apply search_finds keys _ _ x hx hi
      · rw [equal]
        simpa [innerNat, hi] using bounds (outer x) x hx'
      · intro y hy he
        have hy' : y ∈ bucket keys.toFinset outer (outer x) := by
          simpa [filteredKeys, bucket, Fin.ext_iff] using hy
        exact inj (outer x) hy' hx' (by simpa [innerNat, hi] using he)

def figureKeys : List ℕ := [10, 22, 37, 40, 52, 60, 70, 72, 75]

def figureOuter (x : ℕ) : ℕ := ((3*x + 42) % 101) % 9

def figureInner (b x : ℕ) : ℕ :=
  match b with
  | 2 => ((10*x + 18) % 101) % 9
  | 7 => ((23*x + 88) % 101) % 16
  | _ => 0

def figureTable : Array (Secondary ℕ) := build 9 figureKeys figureOuter figureInner

theorem figure_finds : figureKeys.map (search figureTable figureOuter) = figureKeys.map some := by
  decide

theorem figure_secondary_space : arraySpace 9 figureTable = 27 := by
  decide

end CLRS.HashTables.Perfect
