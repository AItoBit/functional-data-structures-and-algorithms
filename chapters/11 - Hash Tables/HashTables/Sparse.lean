import HashTables.Direct
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

namespace CLRS.HashTables.Sparse

structure State (m : ℕ) (α : Type*) where
  sparse : Fin m → ℕ
  dense : ℕ → Option (Fin m)
  payload : Fin m → α
  size : ℕ

/-- Only the size needs initializing. Each other field can contain arbitrary data. -/
def reset (s : State m α) : State m α := { s with size := 0 }

def Valid (s : State m α) :=
  s.size ≤ m ∧ ∀ i < s.size, ∃ k, s.dense i = some k ∧ s.sparse k = i

def Present (s : State m α) (k : Fin m) :=
  s.sparse k < s.size ∧ s.dense (s.sparse k) = some k

instance (s : State m α) (k : Fin m) : Decidable (Present s k) :=
  inferInstanceAs (Decidable (_ ∧ _))

def lookup (s : State m α) (k : Fin m) : Option α :=
  if Present s k then some (s.payload k) else none

theorem reset_valid (s : State m α) : Valid (reset s) := by
  simp [Valid, reset]

theorem reset_empty (s : State m α) (k : Fin m) : lookup (reset s) k = none := by
  simp [lookup, Present, reset]

theorem present_iff (s : State m α) (h : Valid s) (k : Fin m) :
    Present s k ↔ ∃ i < s.size, s.dense i = some k := by
  constructor
  · intro ht
    exact ⟨s.sparse k, ht.1, ht.2⟩
  · rintro ⟨i, hi, hk⟩
    obtain ⟨j, hj, hj'⟩ := h.2 i hi
    have e : j = k := Option.some.inj (hj.symm.trans hk)
    subst j
    exact ⟨hj' ▸ hi, hj' ▸ hk⟩

def replace (s : State m α) (k : Fin m) (x : α) : State m α :=
  { s with payload := Function.update s.payload k x }

def extend (s : State m α) (k : Fin m) (x : α) : State m α :=
  ⟨Function.update s.sparse k s.size, Function.update s.dense s.size (some k),
    Function.update s.payload k x, s.size + 1⟩

def insert (s : State m α) (k : Fin m) (x : α) : State m α :=
  if Present s k then replace s k x
  else if s.size < m then extend s k x else s

theorem room (s : State m α) (h : Valid s) (k : Fin m) (hk : ¬ Present s k) :
    s.size < m := by
  classical
  let addr (i : Fin s.size) : Fin m := (h.2 i i.isLt).choose
  have hd (i : Fin s.size) : s.dense i = some (addr i) :=
    (h.2 i i.isLt).choose_spec.1
  have hs (i : Fin s.size) : s.sparse (addr i) = i :=
    (h.2 i i.isLt).choose_spec.2
  have inj : Function.Injective addr := by
    intro i j e
    exact Fin.ext ((hs i).symm.trans ((congrArg s.sparse e).trans (hs j)))
  have avoid : ∀ i, addr i ≠ k := fun i e =>
    hk ((present_iff s h k).mpr ⟨i, i.isLt, e ▸ hd i⟩)
  let f : Option (Fin s.size) → Fin m := fun i => i.elim k addr
  have fi : Function.Injective f := by
    intro i j e
    cases i <;> cases j
    · rfl
    · exact (avoid _ e.symm).elim
    · exact (avoid _ e).elim
    · exact congrArg some (inj e)
  have hc := Fintype.card_le_of_injective f fi
  simpa using hc


theorem extend_valid (s : State m α) (h : Valid s) (k : Fin m) (x : α)
    (hk : ¬ Present s k) : Valid (extend s k x) := by
  have bound := room s h k hk
  refine ⟨by change s.size + 1 ≤ m; omega, ?_⟩
  intro i hi
  change i < s.size + 1 at hi
  by_cases e : i = s.size
  · subst i; exact ⟨k, Function.update_self .., Function.update_self ..⟩
  · have ilt : i < s.size := by omega
    obtain ⟨j, hj, hj'⟩ := h.2 i ilt
    have jk : j ≠ k := fun eq => hk ((present_iff s h k).mpr ⟨i, ilt, eq ▸ hj⟩)
    exact ⟨j, (Function.update_of_ne e _ _).trans hj, (Function.update_of_ne jk _ _).trans hj'⟩

theorem insert_valid (s : State m α) (h : Valid s) (k : Fin m) (x : α) :
    Valid (insert s k x) := by
  unfold insert
  split
  · exact h
  · rename_i hn
    rw [if_pos (room s h k hn)]
    exact extend_valid s h k x hn

theorem insert_lookup (s : State m α) (h : Valid s) (k j : Fin m) (x : α) :
    lookup (insert s k x) j = if j = k then some x else lookup s j := by
  by_cases hk : Present s k
  · change lookup (if Present s k then _ else _) j = _
    rw [if_pos hk]
    by_cases hj : j = k
    · subst j; rw [lookup, if_pos (show Present (replace s k x) k from hk)]; simp [replace]
    · have eq : Present (replace s k x) j ↔ Present s j := Iff.rfl
      simp [lookup, replace, Present, hj]
  · have bound := room s h k hk
    have hv := extend_valid s h k x hk
    rw [insert, if_neg hk, if_pos bound]
    by_cases hj : j = k
    · subst j
      have hp : Present (extend s k x) k :=
        (present_iff _ hv k).mpr ⟨s.size, Nat.lt_succ_self _, Function.update_self ..⟩
      rw [lookup, if_pos hp]
      simp [extend]
    · have eq : Present (extend s k x) j ↔ Present s j := by
        rw [present_iff _ hv, present_iff _ h]
        constructor
        · rintro ⟨i, hi, her⟩
          change i < s.size + 1 at hi
          by_cases ie : i = s.size
          · subst i
            simp [extend, Ne.symm hj] at her
          · exact ⟨i, by omega, (Function.update_of_ne ie _ _).symm.trans her⟩
        · rintro ⟨i, hi, her⟩
          exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self _),
            (Function.update_of_ne (Nat.ne_of_lt hi) _ _).trans her⟩
      simp only [if_neg hj, lookup, eq]
      simp [extend, hj]

/-- Overwrite the removed dense position with the last key and repair its
backpointer. Bytes above the new size may retain their old values. -/
def moveLast (s : State m α) (i : ℕ) (last : Fin m) : State m α :=
  ⟨Function.update s.sparse last i, Function.update s.dense i (some last),
    s.payload, s.size - 1⟩

def erase (s : State m α) (k : Fin m) : State m α :=
  if Present s k then
    match s.dense (s.size - 1) with
    | none => s
    | some last => moveLast s (s.sparse k) last
  else s

theorem move_valid (s : State m α) (h : Valid s) (k last : Fin m)
    (hk : Present s k)
    (back : s.sparse last = s.size - 1) : Valid (moveLast s (s.sparse k) last) := by
  refine ⟨Nat.le_trans (Nat.sub_le ..) h.1, ?_⟩
  intro i hi
  change i < s.size - 1 at hi
  by_cases e : i = s.sparse k
  · subst i; exact ⟨last, Function.update_self .., Function.update_self ..⟩
  · obtain ⟨j,hj,hj'⟩ := h.2 i (by have := hk.1; omega)
    have hne : j ≠ last := fun q => by subst j; omega
    exact ⟨j, (Function.update_of_ne e _ _).trans hj, (Function.update_of_ne hne _ _).trans hj'⟩

theorem erase_spec (s : State m α) (h : Valid s) (k : Fin m) :
    Valid (erase s k) ∧ ∀ j, lookup (erase s k) j = if j = k then none else lookup s j := by
  by_cases hk : Present s k
  · have kb := hk.1
    obtain ⟨last, hl, back⟩ := h.2 (s.size - 1) (by omega)
    simp only [erase, if_pos hk, hl]
    have hv := move_valid s h k last hk back
    refine ⟨hv, fun j => ?_⟩
    have mem : Present (moveLast s (s.sparse k) last) j ↔ j ≠ k ∧ Present s j := by
      rw [present_iff _ hv]
      constructor
      · rintro ⟨i, hi, hi'⟩
        change i < s.size - 1 at hi
        by_cases e : i = s.sparse k
        · subst i
          have jl : last = j := by simpa [moveLast] using hi'
          subst j
          exact ⟨fun eq => by rw [← eq, back] at hi; omega, ⟨back ▸ (by omega : s.size - 1 < s.size), back ▸ hl⟩⟩
        · have e' : s.dense i = some j := (Function.update_of_ne e _ _).symm.trans hi'
          have hold := (present_iff s h j).mpr ⟨i, by omega, e'⟩
          obtain ⟨l, hl', hlb⟩ := h.2 i (by omega)
          have je : l = j := Option.some.inj (hl'.symm.trans e')
          subst l
          exact ⟨fun eq => e (by simpa [eq] using hlb.symm), hold⟩
      · rintro ⟨ne, hp⟩
        by_cases jl : j = last
        · subst j
          refine ⟨s.sparse k, ?_, Function.update_self ..⟩
          change s.sparse k < s.size - 1
          have hn : s.sparse k ≠ s.size - 1 := fun e => ne (Option.some.inj (hl.symm.trans (e ▸ hk.2)))
          omega
        · refine ⟨s.sparse j, ?_, ?_⟩
          · change s.sparse j < s.size - 1
            have hb := hp.1
            have hn : s.sparse j ≠ s.size - 1 := fun e => jl (Option.some.inj ((e ▸ hp.2).symm.trans hl))
            omega
          · have hn : s.sparse j ≠ s.sparse k := fun e => ne (Option.some.inj (hp.2.symm.trans (e.symm ▸ hk.2)))
            exact (Function.update_of_ne hn _ _).trans hp.2
    unfold lookup
    rw [if_congr mem rfl rfl]
    by_cases e : j = k <;> simp [e, moveLast]
  · refine ⟨by simpa [erase, hk] using h, fun j => ?_⟩
    by_cases e : j = k
    · subst j; simp [erase, hk, lookup]
    · simp [erase, hk, e]

end CLRS.HashTables.Sparse
