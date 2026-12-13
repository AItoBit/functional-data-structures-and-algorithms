import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

namespace CLRS.Augment.CountPairs

variable {α σ : Type*} [LinearOrder α]

/-- Abstract backend for insertion and strict lower rank, with exact
membership multiplicities and a charge for each operation. -/
structure RankOps (α σ : Type*) [LinearOrder α] where
  empty : σ
  add : α → σ → σ
  lower : α → σ → ℕ
  addWork : α → σ → ℕ
  lowerWork : α → σ → ℕ
  represents : σ → List α → Prop
  empty_ok : represents empty []
  add_ok : ∀ a s xs, represents s xs → represents (add a s) (a :: xs)
  lower_ok : ∀ a s xs, represents s xs →
    lower a s = (xs.filter fun x => decide (x < a)).length
  add_bound : ∀ a s xs, represents s xs →
    addWork a s ≤ 2 * Nat.log 2 (xs.length + 1) + 2
  lower_bound : ∀ a s xs, represents s xs →
    lowerWork a s ≤ 2 * Nat.log 2 (xs.length + 1) + 2

def inversions : List α → ℕ
  | [] => 0
  | a :: xs => (xs.filter fun x => decide (x < a)).length + inversions xs

/-- Process the input from right to left. At each step the backend contains
the entire suffix, so all and only strict inversions with this left endpoint
contribute to its lower-rank query. -/
def inversionWalk (ops : RankOps α σ) : List α → σ × ℕ × ℕ
  | [] => (ops.empty,0,0)
  | a :: xs =>
    let (s, c, w) := inversionWalk ops xs
    (ops.add a s, ops.lower a s + c, ops.addWork a s + ops.lowerWork a s + w)

theorem inversionWalk_correct (ops : RankOps α σ) (xs : List α) :
    ops.represents (inversionWalk ops xs).1 xs ∧
      (inversionWalk ops xs).2.1 = inversions xs := by
  induction xs with
  | nil => exact ⟨ops.empty_ok,rfl⟩
  | cons a xs ih =>
    refine ⟨ops.add_ok _ _ _ ih.1, ?_⟩
    simp only [inversionWalk, inversions]
    rw [ops.lower_ok _ _ _ ih.1, ih.2]

theorem inversionWalk_bound (ops : RankOps α σ) (xs : List α) :
    (inversionWalk ops xs).2.2 ≤ xs.length * (4 * Nat.log 2 (xs.length+1) + 4) := by
  induction xs with
  | nil => simp [inversionWalk]
  | cons a xs ih =>
    let s := (inversionWalk ops xs).1
    have hr := (inversionWalk_correct ops xs).1
    have ha := ops.add_bound a s xs hr
    have hq := ops.lower_bound a s xs hr
    have lg : Nat.log 2 (xs.length + 1) ≤ Nat.log 2 ((a :: xs).length + 1) :=
      Nat.log_mono_right (by simp)
    have hm := Nat.mul_le_mul_left xs.length
      (show 4 * Nat.log 2 (xs.length+1) + 4 ≤
        4 * Nat.log 2 ((a :: xs).length+1) + 4 by omega)
    simp only [List.length_cons] at lg hm
    rw [List.length_cons, Nat.add_mul]
    change ops.addWork a s + ops.lowerWork a s + (inversionWalk ops xs).2.2 ≤ _
    omega

/-- A fixed cut in the circle's cyclic endpoint order sends each chord to
one ordered pair of endpoint ranks. Distinctness of endpoints is kept
separate from this shape. -/
structure Chord (α : Type*) where
  lo : α
  hi : α

def Interleaves (a b : Chord α) : Prop :=
  (a.lo < b.lo ∧ b.lo < a.hi ∧ a.hi < b.hi) ∨
    (b.lo < a.lo ∧ a.lo < b.hi ∧ b.hi < a.hi)

instance (a b : Chord α) : Decidable (Interleaves a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

def chordPairs : List (Chord α) → ℕ
  | [] => 0
  | a :: xs => (xs.filter fun b => decide (Interleaves a b)).length + chordPairs xs

/-- Ordered endpoints in a sorted list of chords. -/
def endpoints (xs : List (Chord α)) : List α :=
  xs.flatMap (fun x => [x.lo,x.hi])

omit [LinearOrder α] in
theorem lo_mem_endpoints (x : Chord α) (xs : List (Chord α)) (h : x ∈ xs) :
    x.lo ∈ endpoints xs :=
  List.mem_flatMap.mpr ⟨x,h,by simp⟩

omit [LinearOrder α] in
theorem hi_mem_endpoints (x : Chord α) (xs : List (Chord α)) (h : x ∈ xs) :
    x.hi ∈ endpoints xs :=
  List.mem_flatMap.mpr ⟨x,h,by simp⟩

theorem chord_window {a b : Chord α} (h : b.lo < a.lo) :
    Interleaves a b ↔ a.lo < b.hi ∧ b.hi < a.hi := by
  simp [Interleaves, not_lt_of_gt h, h]

theorem lower_difference (lo hi : α) (xs : List α) (h : lo < hi)
    (fresh : lo ∉ xs) :
    (xs.filter fun x => decide (x < hi)).length -
      (xs.filter fun x => decide (x < lo)).length =
        (xs.filter fun x => decide (lo < x ∧ x < hi)).length := by
  have eq : (xs.filter fun x => decide (x < hi)).length =
      (xs.filter fun x => decide (x < lo)).length +
        (xs.filter fun x => decide (lo < x ∧ x < hi)).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ne : a ≠ lo := fun he => fresh (by simp [he])
      have ih := ih (fun hk => fresh (List.mem_cons_of_mem _ hk))
      by_cases hal : a < lo
      · have hah := hal.trans h
        have hla := not_lt_of_gt hal
        simp [hal,hah,hla,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · have hla : lo < a := lt_of_le_of_ne (le_of_not_gt hal) (Ne.symm ne)
        by_cases hah : a < hi
        · simp [hal,hah,hla,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        · simp [hal,hah,hla,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega

/-- The order-statistic tree stores only the earlier closing endpoints.
The list is in decreasing opening order because the recursion processes
its tail first. A window query counts crossings even for nested chords
and excludes those whose closing endpoint is already outside the window. -/
def chordWalk (ops : RankOps α σ) : List (Chord α) → σ × ℕ × ℕ
  | [] => (ops.empty,0,0)
  | a :: xs =>
    let (s,c,w) := chordWalk ops xs
    (ops.add a.hi s, (ops.lower a.hi s - ops.lower a.lo s) + c,
     ops.lowerWork a.hi s + ops.lowerWork a.lo s + ops.addWork a.hi s + w)

theorem chordWalk_correct (ops : RankOps α σ) (xs : List (Chord α))
    (ordered : xs.Pairwise (fun a b => b.lo < a.lo))
    (endpointsDistinct : (endpoints xs).Nodup)
    (proper : ∀ x ∈ xs, x.lo < x.hi) :
    ops.represents (chordWalk ops xs).1 (xs.map Chord.hi) ∧
      (chordWalk ops xs).2.1 = chordPairs xs := by
  induction xs with
  | nil => exact ⟨ops.empty_ok,rfl⟩
  | cons a xs ih =>
    have hpair := List.pairwise_cons.mp ordered
    have hnd : (a.lo :: a.hi :: endpoints xs).Nodup := endpointsDistinct
    have hsub := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have hin := ih hpair.2 hsub (fun x hx => proper x (List.mem_cons_of_mem _ hx))
    refine ⟨ops.add_ok _ _ _ hin.1, ?_⟩
    have hf : a.lo ∉ xs.map Chord.hi := by
      intro hx
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp hx
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (eq ▸ hi_mem_endpoints b xs hb))
    have same : ((List.map Chord.hi xs).filter
        fun x => decide (a.lo < x ∧ x < a.hi)).length =
        (xs.filter fun b => decide (Interleaves a b)).length := by
      rw [List.filter_map]
      rw [List.length_map]
      congr 1
      apply List.filter_congr
      intro b hb
      simp only [Function.comp_apply, chord_window (hpair.1 b hb)]
    simp only [chordWalk, chordPairs]
    rw [ops.lower_ok _ _ _ hin.1, ops.lower_ok _ _ _ hin.1, hin.2,
      lower_difference _ _ _ (proper a (by simp)) hf, same]

theorem chordWalk_rep (ops : RankOps α σ) (xs : List (Chord α)) :
    ops.represents (chordWalk ops xs).1 (xs.map Chord.hi) := by
  induction xs with
  | nil => exact ops.empty_ok
  | cons a xs ih => exact ops.add_ok _ _ _ ih

theorem chordWalk_bound (ops : RankOps α σ) (xs : List (Chord α)) :
    (chordWalk ops xs).2.2 ≤ xs.length * (6 * Nat.log 2 (xs.length+1) + 6) := by
  induction xs with
  | nil => simp [chordWalk]
  | cons a xs ih =>
    let s := (chordWalk ops xs).1
    have hr := chordWalk_rep ops xs
    have ha := ops.add_bound a.hi s _ hr
    have hl := ops.lower_bound a.lo s _ hr
    have hh := ops.lower_bound a.hi s _ hr
    simp only [List.length_map] at ha hl hh
    have lg : Nat.log 2 (xs.length + 1) ≤ Nat.log 2 ((a :: xs).length + 1) :=
      Nat.log_mono_right (by simp)
    have hm := Nat.mul_le_mul_left xs.length
      (show 6 * Nat.log 2 (xs.length+1) + 6 ≤
        6 * Nat.log 2 ((a :: xs).length+1) + 6 by omega)
    simp only [List.length_cons] at lg hm
    rw [List.length_cons, Nat.add_mul]
    change ops.lowerWork a.hi s + ops.lowerWork a.lo s + ops.addWork a.hi s +
      (chordWalk ops xs).2.2 ≤ _
    omega

end CLRS.Augment.CountPairs
