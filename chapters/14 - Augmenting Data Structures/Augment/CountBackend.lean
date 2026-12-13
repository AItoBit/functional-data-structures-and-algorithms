import Augment.CountPairs
import Augment.OrderStatistics
import Augment.Insert
import Mathlib.Data.Prod.Lex

namespace CLRS.Augment.CountPairs

open OrderStatistics
open CLRS.RedBlack (Valid size size_inorder)

variable {α : Type*} [LinearOrder α]

/-- A serial number breaks ties. The zero serial is reserved for cuts; all
stored serials are positive. Thus even a repeated input key does not turn
an equality into a strict inversion. -/
abbrev Ranked (α : Type*) := OTree (α ×ₗ ℕ)

def item (a : α) (t : Ranked α) : α ×ₗ ℕ := toLex (a,cachedSize t + 1)

def first (p : α ×ₗ ℕ) : α := (ofLex p).1

def serial (p : α ×ₗ ℕ) : ℕ := (ofLex p).2

def Rep (t : Ranked α) (xs : List α) : Prop :=
  Sound t ∧ Valid (forget t) ∧ ((contents t).map first).Perm xs ∧
  ∀ p ∈ contents t, 0 < serial p ∧ serial p ≤ xs.length

theorem size_rep (t : Ranked α) (xs : List α) (h : Rep t xs) :
    (contents t).length = xs.length := by simpa using h.2.2.1.length_eq

theorem add_rep (a : α) (t : Ranked α) (xs : List α) (h : Rep t xs) :
    Rep (insert sizeSpec (item a t) t) (a :: xs) := by
  let k := item a t
  have ref := insert_refines sizeSpec k t h.1
  have lim : serial k = xs.length + 1 := by
    change cachedSize t + 1 = _
    rw [size_length t h.1, size_rep t xs h]
  have fresh : k ∉ contents t := fun mem => by
    have := (h.2.2.2 _ mem).2
    omega
  have vp := CLRS.RedBlack.Insertion.insert_valid k (forget t) h.2.1 fresh
  have perm : (contents (insert sizeSpec k t)).Perm (k :: contents t) := by
    change (CLRS.RedBlack.inorder (forget (insert sizeSpec k t))).Perm _
    rw [ref.2]
    exact CLRS.RedBlack.Insertion.insert_perm k (forget t)
  refine ⟨ref.1, ?_, ?_, ?_⟩
  · rw [ref.2]; exact vp
  · exact (perm.map first).trans (h.2.2.1.cons a)
  · intro p mem
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | old
    · simp [lim]
    · have hp := h.2.2.2 _ old
      exact ⟨hp.1,Nat.le_succ_of_le hp.2⟩

theorem cutoff (p : α ×ₗ ℕ) (a : α) : p < toLex (a,0) ↔ first p < a := by
  change toLex (ofLex p) < toLex (a,0) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  simp [first]

theorem rank_rep (a : α) (t : Ranked α) (xs : List α) (h : Rep t xs) :
    (lowerRank (toLex (a,0)) t).1 = (xs.filter fun x => decide (x < a)).length := by
  rw [lowerRank_count _ _ h.1 (h.2.1.1.imp (fun e => e.le))]
  have p := h.2.2.1.filter (fun x => decide (x < a))
  rw [List.filter_map] at p
  have eq : (fun x : α ×ₗ ℕ => decide (x < toLex (a,0))) =
      ((fun x : α => decide (x < a)) ∘ first) := by
    funext x
    simp [cutoff]
  rw [eq]
  simpa only [List.length_map] using p.length_eq

theorem add_charge (a : α) (t : Ranked α) (xs : List α) (h : Rep t xs) :
    (Insert.run sizeSpec (item a t) t).visits ≤ 2 * Nat.log 2 (xs.length+1) + 2 := by
  have eq := congrArg CLRS.RedBlack.Insertion.Result.visits
    (Insert.run_spec sizeSpec (item a t) t h.1).2
  change _ = _ at eq
  have b := CLRS.RedBlack.Insertion.visits_logarithmic (item a t) (forget t) h.2.1
  rw [← size_inorder, size_rep t xs h] at b
  exact eq.trans_le (b.trans (Nat.le_add_right ..))

theorem lower_charge (a : α) (t : Ranked α) (xs : List α) (h : Rep t xs) :
    (lowerRank (toLex (a,0)) t).2 ≤ 2 * Nat.log 2 (xs.length+1) + 2 := by
  have b := depth_logarithmic t h.1 h.2.1
  rw [size_length t h.1, size_rep t xs h] at b
  exact (lowerRank_cost _ _).trans (b.trans (Nat.le_add_right ..))

def backend (α : Type*) [LinearOrder α] : RankOps α (Ranked α) where
  empty := .empty
  add a t := insert sizeSpec (item a t) t
  lower a t := (lowerRank (toLex (a,0)) t).1
  addWork a t := (Insert.run sizeSpec (item a t) t).visits
  lowerWork a t := (lowerRank (toLex (a,0)) t).2
  represents := Rep
  empty_ok := by
    simp [Rep, Sound, Consistent, Valid, contents, forget, CLRS.RedBlack.inorder, CLRS.RedBlack.color, CLRS.RedBlack.Balanced.empty]
    exact ⟨0,.empty⟩
  add_ok := add_rep
  lower_ok := rank_rep
  add_bound := add_charge
  lower_bound := lower_charge

def countInversions (xs : List α) : ℕ × ℕ := (inversionWalk (backend α) xs).2

theorem countInversions_spec (xs : List α) :
    (countInversions xs).1 = inversions xs ∧
      (countInversions xs).2 ≤ xs.length * (4 * Nat.log 2 (xs.length+1) + 4) :=
  ⟨(inversionWalk_correct (backend α) xs).2,inversionWalk_bound (backend α) xs⟩

end CLRS.Augment.CountPairs
