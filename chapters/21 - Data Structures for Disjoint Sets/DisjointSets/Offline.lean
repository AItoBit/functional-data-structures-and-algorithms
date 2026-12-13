import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

namespace CLRS.DisjointSets.Offline

/-- Select the first eligible item and return the input with that item removed. -/
def pop (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs => if p x then some (x,xs) else (pop p xs).map fun (a,rest) => (a,x::rest)

structure Arrival where
  key : ℕ
  time : ℕ
  deriving DecidableEq, Repr

abbrev Output := List (ℕ × ℕ)

def bySlot (keys : List Arrival) : List ℕ → Output
  | [] => []
  | t :: ts =>
    match pop (fun a => decide (a.time ≤ t)) keys with
    | none => bySlot keys ts
    | some (a,rest) => (t,a.key) :: bySlot rest ts

def byKey (slots : List ℕ) : List Arrival → Output
  | [] => []
  | a :: as =>
    match pop (fun t => decide (a.time ≤ t)) slots with
    | none => byKey slots as
    | some (t,rest) => (t,a.key) :: byKey rest as

/-- Exchanging the two traversal orders preserves the assignment. This
commutation lemma holds even before imposing the key and slot orderings. -/
theorem transpose (a : Arrival) (as : List Arrival) (slots : List ℕ) :
    (bySlot (a::as) slots).Perm
      (match pop (fun t => decide (a.time ≤ t)) slots with
       | none => bySlot as slots
       | some (t,rest) => (t,a.key) :: bySlot as rest) := by
  induction slots generalizing as with
  | nil => exact .nil
  | cons t ts ih =>
    by_cases h : a.time ≤ t
    · simp [bySlot,pop,h]
    · cases e : pop (fun u => decide (a.time ≤ u)) ts with
      | none =>
        have rec := ih as
        simp only [e] at rec
        cases f : pop (fun b => decide (b.time ≤ t)) as with
        | none =>
          simpa [bySlot,pop,h,e,f] using rec
        | some s =>
          rcases s with ⟨b,rest⟩
          have rec' := ih rest
          simpa [bySlot,pop,h,e,f] using rec'.cons (t,b.key)
      | some o =>
        obtain ⟨u,us⟩ := o
        cases f : pop (fun b => decide (b.time ≤ t)) as with
        | none =>
          simpa [bySlot,pop,h,e,f] using ih as
        | some s =>
          rcases s with ⟨b,rest⟩
          have hh := ih rest
          rw [e] at hh
          have qq := (hh.cons (t,b.key)).trans (.swap _ _ _)
          simpa [bySlot,pop,h,e,f] using qq

theorem byKey_correct (keys : List Arrival) (slots : List ℕ) :
    (byKey slots keys).Perm (bySlot keys slots) := by
  induction keys generalizing slots with
  | nil =>
    induction slots with
    | nil => exact .nil
    | cons t ts ih => simpa [byKey,bySlot,pop] using ih
  | cons a as ih =>
    have h := (transpose a as slots).symm
    rw [byKey]
    cases e : pop (fun t => decide (a.time ≤ t)) slots with
    | none => exact (ih slots).trans (by simpa only [e] using h)
    | some o =>
      rcases o with ⟨t,rest⟩
      exact ((ih rest).cons (t,a.key)).trans (by simpa only [e] using h)

theorem pop_first {p : α → Bool} {as rest : List α} {a : α}
    (eq : pop p as = some (a,rest)) :
    ∃ pre post, as = pre ++ a :: post ∧ rest = pre ++ post ∧ p a = true ∧
      ∀ b ∈ pre, p b = false := by
  induction as generalizing rest with
  | nil => simp [pop] at eq
  | cons x xs ih =>
    by_cases h : p x = true
    · simp [pop,h] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨[],xs,rfl,rfl,h,by simp⟩
    · cases e : pop p xs with
      | none => simp [pop,h,e] at eq
      | some o =>
        obtain ⟨b,bs⟩ := o
        simp [pop,h,e] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨pre,post,rfl,rfl,hb,hp⟩ := ih e
        refine ⟨x::pre,post,rfl,rfl,hb,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Bool.eq_false_iff.mpr h
        · exact hp c hc

theorem online_pick_minimal {as rest : List Arrival} {t : ℕ} {a : Arrival}
    (ord : as.Pairwise fun x y => x.key ≤ y.key)
    (e : pop (fun x => decide (x.time ≤ t)) as = some (a,rest)) :
    a.time ≤ t ∧ ∀ b ∈ as, b.time ≤ t → a.key ≤ b.key := by
  obtain ⟨pre,post,rfl,rfl,yes,no⟩ := pop_first e
  refine ⟨of_decide_eq_true yes,?_⟩
  intro b mem hb
  rcases List.mem_append.mp mem with mem | mem
  · have := no b mem
    simp [hb] at this
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ mem

def solve (batches : List (List ℕ)) (m : ℕ) : Output :=
  let keys := (batches.zipIdx).flatMap fun (xs,t) => xs.map (fun x => Arrival.mk x t)
  byKey (List.range m) (keys.mergeSort fun x y => x.key ≤ y.key)

def exercise : Output := (solve [[4,8],[3],[9,2,6],[],[],[1,7],[5]] 6).mergeSort
  (fun a b => a.1 ≤ b.1)

#eval exercise

end CLRS.DisjointSets.Offline
