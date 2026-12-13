import Augment.RectangleSweep
import Augment.IntervalCached
import Augment.Insert
import Augment.Erase

namespace CLRS.Augment.RectangleSweep

open CLRS.RedBlack (Valid size size_inorder)
open Interval (Cached Entry Key key entry intervalSpec cachedSearch cachedSearch_log cachedSearch_spec)

variable {α : Type*} [LinearOrder α] {n : ℕ}

abbrev Tagged (α : Type*) := α ×ₗ ℕ

/-- Unique tags distinguish even geometrically identical rectangles. The
query uses the two outer tags, so touching y endpoints remain inclusive. -/
def storedInterval (rs : Fin n → Rectangle α) (j : Fin n) : Entry (Tagged α) :=
  ⟨toLex ((rs j).ylo,j.val+1), toLex ((rs j).yhi,j.val+1)⟩

def queryInterval (rs : Fin n → Rectangle α) (i : Fin n) : Entry (Tagged α) :=
  ⟨toLex ((rs i).ylo,0), toLex ((rs i).yhi,n+1)⟩

def indexKey (rs : Fin n → Rectangle α) (i : Fin n) : Key (Tagged α) :=
  key (storedInterval rs i)

omit [LinearOrder α] in
theorem indexKey_injective (rs : Fin n → Rectangle α) : Function.Injective (indexKey rs) := by
  intro i j h
  have e := congrArg (fun p : Key (Tagged α) => (ofLex ((ofLex p).1)).2) h
  apply Fin.ext
  exact Nat.add_right_cancel e

theorem interval_overlap (rs : Fin n → Rectangle α) (i j : Fin n) :
    Interval.Overlap .closed (queryInterval rs i) (storedInterval rs j) ↔
      YOverlap (rs i) (rs j) := by
  change toLex ((rs j).ylo,j.val+1) ≤ toLex ((rs i).yhi,n+1) ∧
    toLex ((rs i).ylo,0) ≤ toLex ((rs j).yhi,j.val+1) ↔ _
  rw [Prod.Lex.toLex_le_toLex,Prod.Lex.toLex_le_toLex]
  simp only [Nat.succ_le_succ_iff,Nat.zero_le,and_true]
  have jl : j.val ≤ n := j.isLt.le
  simp [jl, YOverlap, le_iff_lt_or_eq, and_comm]

abbrev keys (t : Cached (Tagged α)) := CLRS.RedBlack.inorder (forget t)

def Rep (rs : Fin n → Rectangle α) (t : Cached (Tagged α)) (a : Finset (Fin n)) : Prop :=
  Consistent intervalSpec t ∧ Valid (forget t) ∧
    ∀ k, k ∈ keys t ↔ ∃ i ∈ a, indexKey rs i = k

theorem rep_nodup (rs : Fin n → Rectangle α) (t : Cached (Tagged α)) (a : Finset (Fin n))
    (h : Rep rs t a) : (keys t).Nodup :=
  h.2.1.1.imp (fun e => e.ne)

theorem rep_bound (rs : Fin n → Rectangle α) (t : Cached (Tagged α)) (a : Finset (Fin n))
    (h : Rep rs t a) : size (forget t) ≤ a.card := by
  rw [← size_inorder]
  have sub : (keys t).toFinset ⊆ a.image (indexKey rs) := by
    intro k hk
    exact Finset.mem_image.mpr ((h.2.2 k).mp (List.mem_toFinset.mp hk))
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [List.toFinset_card_of_nodup (rep_nodup rs t a h)] at card

theorem rep_add (rs : Fin n → Rectangle α) (i : Fin n) (t : Cached (Tagged α))
    (a : Finset (Fin n)) (h : Rep rs t a) (fresh : i ∉ a) :
    Rep rs (insert intervalSpec (indexKey rs i) t) (_root_.Insert.insert i a) := by
  let k := indexKey rs i
  have ref := insert_refines intervalSpec k t h.1
  have hk : k ∉ keys t := by
    intro hk
    obtain ⟨j,hj,e⟩ := (h.2.2 k).mp hk
    have e' : j = i := indexKey_injective rs e
    exact fresh (e' ▸ hj)
  refine ⟨ref.1, ?_, ?_⟩
  · rw [ref.2]
    exact CLRS.RedBlack.Insertion.insert_valid k (forget t) h.2.1 hk
  · intro j
    change j ∈ CLRS.RedBlack.inorder (forget (insert intervalSpec k t)) ↔ _
    rw [ref.2, (CLRS.RedBlack.Insertion.insert_perm k (forget t)).mem_iff,
      List.mem_cons, h.2.2]
    constructor
    · rintro (eq | ⟨m,hm,eq⟩)
      · exact ⟨i,Finset.mem_insert_self _ _,eq.symm⟩
      · exact ⟨m,Finset.mem_insert_of_mem hm,eq⟩
    · rintro ⟨m,hm,eq⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact Or.inl eq.symm
      · exact Or.inr ⟨m,hm,eq⟩

theorem rep_erase (rs : Fin n → Rectangle α) (i : Fin n) (t : Cached (Tagged α))
    (a : Finset (Fin n)) (h : Rep rs t a) :
    Rep rs (erase intervalSpec (indexKey rs i) t) (a.erase i) := by
  let k := indexKey rs i
  have ref := erase_refines intervalSpec k t h.1
  refine ⟨ref.1, ?_, ?_⟩
  · rw [ref.2]
    exact CLRS.RedBlack.Delete.erase_valid k h.2.1
  · intro j
    change j ∈ CLRS.RedBlack.inorder (forget (erase intervalSpec k t)) ↔ _
    rw [ref.2, CLRS.RedBlack.Delete.erase_keys k (forget t) h.2.1.1]
    letI : BEq (Key (Tagged α)) := instBEqOfDecidableEq
    letI : LawfulBEq (Key (Tagged α)) := inferInstance
    have he : j ∈ (keys t).erase k ↔ j ≠ k ∧ j ∈ keys t :=
      (rep_nodup rs t a h).mem_erase_iff
    change j ∈ (keys t).erase k ↔ _
    rw [he, h.2.2]
    constructor
    · rintro ⟨ne,m,hm,eq⟩
      exact ⟨m,Finset.mem_erase.mpr ⟨fun e => ne (by simpa [e] using eq.symm),hm⟩,eq⟩
    · rintro ⟨m,hm,eq⟩
      obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hm
      exact ⟨fun e => ne (indexKey_injective rs (eq.trans e)),m,hm,eq⟩

theorem rep_query (rs : Fin n → Rectangle α) (i : Fin n) (t : Cached (Tagged α))
    (a : Finset (Fin n)) (h : Rep rs t a) :
    (cachedSearch .closed (queryInterval rs i) t).1.isSome = true ↔
      ∃ j ∈ a, YOverlap (rs i) (rs j) := by
  have spec := cachedSearch_spec .closed (queryInterval rs i) h.1 (h.2.1.1.imp (fun e => e.le))
  cases q : (cachedSearch .closed (queryInterval rs i) t).1 with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨j,hj,hov⟩
    exact (spec.1.mp q) ⟨indexKey rs j, (h.2.2 _).mpr ⟨j,hj,rfl⟩,
      by simpa [indexKey] using (interval_overlap rs i j).mpr hov⟩
  | some y =>
    obtain ⟨hy,hov⟩ := spec.2.1 _ q
    obtain ⟨j,hj,eq⟩ := (h.2.2 _).mp hy
    have ey : y = storedInterval rs j := Interval.key_injective eq.symm
    subst y
    simp only [Option.isSome_some,true_iff]
    exact ⟨j,hj,(interval_overlap rs i j).mp hov⟩

def backend (rs : Fin n → Rectangle α) : IntervalOps rs (Cached (Tagged α)) where
  empty := .empty
  add i t := insert intervalSpec (indexKey rs i) t
  erase i t := erase intervalSpec (indexKey rs i) t
  query i t := (cachedSearch .closed (queryInterval rs i) t).1.isSome
  addWork i t := (Insert.run intervalSpec (indexKey rs i) t).visits
  eraseWork i t := (Erase.run intervalSpec (indexKey rs i) t).visits
  queryWork i t := (cachedSearch .closed (queryInterval rs i) t).2
  holds := Rep rs
  empty_ok := by
    simp [Rep,Consistent, Valid, keys, forget, CLRS.RedBlack.color, CLRS.RedBlack.inorder]
    exact ⟨0,.empty⟩
  add_ok := rep_add rs
  erase_ok := rep_erase rs
  query_ok := rep_query rs
  add_bound := by
    intro i t a h _
    have eq := congrArg CLRS.RedBlack.Insertion.Result.visits
      (Insert.run_spec intervalSpec (indexKey rs i) t h.1).2
    have bd := CLRS.RedBlack.Insertion.visits_logarithmic (indexKey rs i) (forget t) h.2.1
    have lg := Nat.log_mono_right (b:=2) (Nat.add_le_add_right (rep_bound rs t a h) 1)
    change (Insert.run intervalSpec (indexKey rs i) t).visits = _ at eq
    omega
  erase_bound := by
    intro i t a h
    have eq := congrArg CLRS.RedBlack.Delete.Run.visits
      (Erase.run_spec intervalSpec (indexKey rs i) t h.1).2
    have bd := CLRS.RedBlack.Delete.erase_log_visits (indexKey rs i) h.2.1
    have lg := Nat.log_mono_right (b:=2) (Nat.add_le_add_right (rep_bound rs t a h) 1)
    change (Erase.run intervalSpec (indexKey rs i) t).visits = _ at eq
    omega
  query_bound := by
    intro i t a h
    have bd := cachedSearch_log .closed (queryInterval rs i) h.1 h.2.1
    have lg := Nat.log_mono_right (b:=2) (Nat.add_le_add_right (rep_bound rs t a h) 1)
    omega

def detect (rs : Fin n → Rectangle α) : Bool × ℕ :=
  sweep (backend rs) .empty (sortedEvents rs)

theorem detect_spec (rs : Fin n → Rectangle α) (proper : ∀ i, (rs i).Proper) :
    ((detect rs).1 = true ↔ ∃ i j, i ≠ j ∧ Overlap (rs i) (rs j)) ∧
      (detect rs).2 ≤ 2*n * (4 * Nat.log 2 (n+1) + 4) :=
  rectangles rs proper (backend rs)

end CLRS.Augment.RectangleSweep
