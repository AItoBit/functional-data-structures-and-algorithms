import Elementary.Compact

namespace CLRS.Elementary.Objects

variable {α : Type*}

def bypass (p : ℕ) (replacement h : Address) : Address :=
  if h = some p then replacement else h

def without (m : Columns α) (p : ℕ) : Columns α :=
  ⟨m.key, fun i => if i = p then none else bypass p (m.next p) (m.next i),
    fun i => if i = p then none else bypass p (m.prev p) (m.prev i)⟩

/-- Only the removed record and its two neighbors need to be written. -/
def unlink (m : Columns α) (p : ℕ) : Columns α :=
  applyWrites (without m p) [some p, m.prev p, m.next p] m

theorem unlink_eq {m : Columns α} (pair : PairedLinks m) (p : ℕ) :
    unlink m p = without m p := by
  apply columns_ext
  intro i
  rw [unlink, applyWrites_read]
  split
  · rfl
  · rename_i h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Option.some.injEq] at h
    obtain ⟨nip,hp,hn⟩ := h
    have e₁ : m.next i ≠ some p := fun e => hp ((pair i p).mp e).symm
    have e₂ : m.prev i ≠ some p := fun e => hn ((pair p i).mpr e).symm
    simp [Columns.read, without, nip, bypass, e₁, e₂]

theorem bypass_eq_some {p q : ℕ} (neq : q ≠ p) (r h : Address) :
    bypass p r h = some q ↔ h = some q ∨ (h = some p ∧ r = some q) := by
  by_cases e : h = some p <;> simp [bypass, e, Ne.symm neq]

theorem bypass_ne_self {p : ℕ} {r : Address} (hr : r ≠ some p) (h : Address) :
    bypass p r h ≠ some p := by
  by_cases e : h = some p <;> simp [bypass, e, hr]

theorem without_paired {m : Columns α} {p : ℕ}
    (pair : PairedLinks m) (acyc : m.next p ≠ some p) :
    PairedLinks (without m p) := by
  have bacyc : m.prev p ≠ some p := fun e => acyc ((pair p p).mpr e)
  intro i j
  by_cases e₁ : i = p
  · subst i
    by_cases e : j = p
    · simp [without, e]
    · simp [without, e, bypass_ne_self bacyc]
  by_cases e₂ : j = p
  · subst j
    simp [without, e₁, bypass_ne_self acyc]
  simp only [without, e₁, e₂, if_false, bypass_eq_some e₁, bypass_eq_some e₂]
  rw [pair i j, pair i p, pair p j, and_comm]

theorem FreeChain.root_mem {next : ℕ → Address} {h : Address} {ps : List ℕ}
    (chain : FreeChain next h ps) {q : ℕ} (hq : h = some q) : q ∈ ps := by
  cases ps with
  | nil => simp_all [FreeChain]
  | cons p ps =>
    have : p = q := Option.some.inj (chain.1.symm.trans hq)
    simp [this]

theorem FreeChain.next_mem {next : ℕ → Address} {h : Address} {ps : List ℕ}
    (chain : FreeChain next h ps) {q j : ℕ} (hq : q ∈ ps) (ej : next q = some j) : j ∈ ps := by
  induction ps generalizing h with
  | nil => simp at hq
  | cons x xs ih =>
    rcases List.mem_cons.mp hq with rfl | hx
    · exact List.mem_cons_of_mem _ (chain.2.root_mem ej)
    · exact List.mem_cons_of_mem _ (ih chain.2 hx)

theorem FreeChain.no_self {next : ℕ → Address} {h : Address} {ps : List ℕ}
    (chain : FreeChain next h ps) (nodup : ps.Nodup) {p : ℕ} (hp : p ∈ ps) :
    next p ≠ some p := by
  intro bad
  induction ps generalizing h with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨hnot,nd⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp hp with rfl | ht
    · exact hnot (chain.2.root_mem bad)
    · exact ih chain.2 nd ht

def removeAddr (p : ℕ) (ps : List ℕ) := ps.filter (fun q => q != p)

theorem FreeChain.without {m : Columns α} {h : Address} {ps : List ℕ}
    (chain : FreeChain m.next h ps) (nd : ps.Nodup) (p : ℕ) :
    FreeChain (without m p).next (bypass p (m.next p) h) (removeAddr p ps) := by
  induction ps generalizing h with
  | nil =>
    simp [FreeChain] at chain
    simp [FreeChain, bypass, chain, removeAddr]
  | cons q qs ih =>
    have rest := chain.2
    rw [chain.1]
    have nd' := (List.nodup_cons.mp nd).2
    by_cases eq : q = p
    · subst q
      have nmem := (List.nodup_cons.mp nd).1
      have hn : m.next p ≠ some p := fun e => nmem (rest.root_mem e)
      simpa [removeAddr, bypass, hn] using ih rest nd'
    · have step : (CLRS.Elementary.Objects.without m p).next q = bypass p (m.next p) (m.next q) := by
        simp [CLRS.Elementary.Objects.without, eq]
      simpa [removeAddr, bypass, eq, FreeChain, step] using ih rest nd'

structure CompactPool (α : Type*) where
  memory : Columns α
  head : Address
  size : ℕ
  capacity : ℕ

/-- The allocated record occupies the next compact slot. The caller must
initialize its fields before linking it into the live chain. -/
def allocateCompact (s : CompactPool α) : Option (ℕ × CompactPool α) :=
  if s.size < s.capacity then some (s.size, { s with size := s.size+1 }) else none

theorem allocateCompact_none (s : CompactPool α) :
    allocateCompact s = none ↔ s.capacity ≤ s.size := by
  simp [allocateCompact, Nat.not_lt]

theorem allocateCompact_spec {s : CompactPool α} (h : s.size < s.capacity) :
    allocateCompact s = some (s.size, { s with size := s.size+1 }) ∧
      ∀ i, i < s.size+1 ↔ i = s.size ∨ i < s.size := by
  exact ⟨by simp [allocateCompact, h], fun i => by omega⟩

/-- Detach p, move the last record into the hole, then decrement the top. -/
def releaseCompact (s : CompactPool α) (p : ℕ) : CompactPool α :=
  let last := s.size - 1
  let m := unlink s.memory p
  let root := bypass p (s.memory.next p) s.head
  ⟨swapRecords m p last, root.map (swap p last), last, s.capacity⟩

theorem releaseCompact_spec (s : CompactPool α) (live : List ℕ) (p : ℕ)
    (chain : FreeChain s.memory.next s.head live)
    (pair : PairedLinks s.memory) (unique : live.Nodup)
    (occupancy : ∀ i, i ∈ live ↔ i < s.size)
    (hp : p < s.size) :
    let r := releaseCompact s p
    let ps := (removeAddr p live).map (swap p (s.size - 1))
    FreeChain r.memory.next r.head ps ∧ PairedLinks r.memory ∧
      ps.Nodup ∧ (∀ i, i ∈ ps ↔ i < r.size) ∧
      ps.map r.memory.key = (removeAddr p live).map s.memory.key := by
  let last := s.size - 1
  have hlast : last < s.size := by dsimp [last]; omega
  have detached := chain.without unique p
  have dPair := without_paired pair (chain.no_self unique ((occupancy p).mpr hp))
  have sym := Renames.swapRecords dPair p last
  have follows := Follows_map (fun i => (sym i).2.1) detached
  have pair' : PairedLinks (swapRecords (without s.memory p) p last) := by
    rw [swapRecords_equiv dPair]
    exact rename_paired dPair p last
  unfold releaseCompact
  rw [unlink_eq pair]
  refine ⟨follows, pair', ?_, ?_, ?_⟩
  · exact (unique.filter _).map (swap_injective p last)
  · intro i
    change i ∈ (removeAddr p live).map (swap p last) ↔ i < last
    have bound (j : ℕ) : j ∈ removeAddr p live ↔ j < s.size ∧ j ≠ p := by
      simp [removeAddr, occupancy]
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      obtain ⟨js,jp⟩ := (bound j).mp hj
      by_cases jl : j = last
      · subst j
        rw [swap_right]
        omega
      · rw [swap_other jp jl]
        omega
    · intro hi
      refine List.mem_map.mpr ⟨swap p last i, (bound _).mpr ⟨?_, ?_⟩, swap_swap p last i⟩
      · exact (swap_inside hp hlast).mpr (Nat.lt_trans hi hlast)
      · intro e
        have := swap_injective p last (e.trans (swap_right p last).symm)
        omega
  · rw [List.map_map]
    exact List.map_congr_left (fun i _ => (sym i).1)

end CLRS.Elementary.Objects
