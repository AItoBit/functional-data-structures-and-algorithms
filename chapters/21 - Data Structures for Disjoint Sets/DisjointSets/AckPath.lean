import DisjointSets.AckPotential
import Mathlib.Data.Finset.Card

namespace CLRS.DisjointSets.Ackermann

abbrev Edge := ℕ × ℕ

/-- Each pair records the node and original parent rank of one edge
on a find path, in order from the requested node toward the root. -/
def ValidPath (R : ℕ) (es : List Edge) : Prop :=
  (∀ e ∈ es, e.1 < e.2 ∧ e.2 ≤ R) ∧
  es.Pairwise (fun e f => e.2 ≤ f.1)

def levels (a : ℕ) (es : List Edge) : Finset ℕ :=
  ((es.filter fun e => decide (0 < e.1)).map fun e => level a e.1 e.2).toFinset

theorem mem_levels {a k : ℕ} {es : List Edge} :
    k ∈ levels a es ↔ ∃ e ∈ es, 0 < e.1 ∧ level a e.1 e.2 = k := by
  simp only [levels, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he,hp⟩, rfl⟩
    exact ⟨e,he,hp,rfl⟩
  · rintro ⟨e,he,hp,rfl⟩
    exact ⟨e,⟨he,hp⟩,rfl⟩

theorem levels_cons_zero {a : ℕ} {e : Edge} {es : List Edge} (h : e.1 = 0) :
    levels a (e::es) = levels a es := by simp [levels,h]

theorem levels_cons_pos {a : ℕ} {e : Edge} {es : List Edge} (h : 0 < e.1) :
    levels a (e::es) = insert (level a e.1 e.2) (levels a es) := by
  simp [levels,h]

def charge (a R : ℕ) (es : List Edge) : ℕ :=
  (es.map fun e => potential a e.1 e.2 - potential a e.1 R).sum

theorem charge_cons (a R : ℕ) (e : Edge) (es : List Edge) :
    charge a R (e::es) = (potential a e.1 e.2 - potential a e.1 R) + charge a R es := rfl

theorem levels_card {a R : ℕ} {es : List Edge} (h : ValidPath R es) (cap : R < A a 1) :
    (levels a es).card ≤ a := by
  have sub : levels a es ⊆ Finset.range a := by
    intro k hk
    obtain ⟨e, he, pos, rfl⟩ := mem_levels.mp hk
    exact Finset.mem_range.mpr (level_lt pos (h.1 e he).1 ((h.1 e he).2.trans_lt cap))
  simpa using Finset.card_le_card sub

/-- Count exceptional path nodes by their last occurrence of a level.
Any earlier positive-rank node with that level drops by at least one.
A zero rank can appear only at the first node. -/
theorem find_path_bound {a R : ℕ} (es : List Edge) (cap : R < A a 1)
    (h : ValidPath R es) :
    es.length ≤ charge a R es + (levels a es).card +
      (if ∃ e ∈ es, e.1 = 0 then 1 else 0) := by
  classical
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨valid,order⟩ := h
    obtain ⟨cross,sorted⟩ := List.pairwise_cons.mp order
    have Htail : ValidPath R es :=
      ⟨fun f hf => valid f (List.mem_cons_of_mem _ hf), sorted⟩
    specialize ih Htail
    have E := valid e (by simp)
    have tailPos : ∀ f ∈ es, 0 < f.1 := fun f hf =>
      (Nat.zero_le _).trans_lt (E.1.trans_le (cross f hf))
    have noZero : ¬ ∃ f ∈ es, f.1 = 0 := by
      rintro ⟨f,hf,z⟩
      have := tailPos f hf
      omega
    rw [if_neg noZero] at ih
    simp only [List.length_cons,charge_cons]
    by_cases z : e.1 = 0
    · have yes : ∃ f ∈ e::es, f.1 = 0 := ⟨e,by simp,z⟩
      rw [levels_cons_zero z, if_pos yes]
      omega
    · have pos : 0 < e.1 := by omega
      have none : ¬ ∃ f ∈ e::es, f.1 = 0 := by
        rintro ⟨f,hf,zz⟩
        rcases List.mem_cons.mp hf with rfl | hf
        · exact z zz
        · exact noZero ⟨f,hf,zz⟩
      rw [levels_cons_pos pos, if_neg none]
      by_cases existsLater : level a e.1 e.2 ∈ levels a es
      · obtain ⟨f,hf,_,eq⟩ := mem_levels.mp existsLater
        have drop := potential_drop pos E.1 (cross f hf)
          (Htail.1 f hf).1 (Htail.1 f hf).2 cap eq.symm
        rw [Finset.insert_eq_of_mem existsLater]
        omega
      · rw [Finset.card_insert_of_not_mem existsLater]
        omega

/-- Count the final root visit as well. This is the find-set amortized
bound of Lemma 21.13 in units of one node visit. -/
theorem find_charge {a R : ℕ} (es : List Edge) (cap : R < A a 1)
    (h : ValidPath R es) :
    es.length + 1 ≤ charge a R es + (a + 2) := by
  classical
  have m := find_path_bound es cap h
  have l := levels_card h cap
  split at m <;> omega

end CLRS.DisjointSets.Ackermann
