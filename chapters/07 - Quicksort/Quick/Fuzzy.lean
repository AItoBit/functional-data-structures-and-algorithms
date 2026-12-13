import Mathlib.Data.List.Sort

namespace CLRS.Quick.Fuzzy

structure Interval (α : Type*) [LE α] where
  lo : α
  hi : α
  proper : lo ≤ hi

variable {α : Type*} [LinearOrder α]
abbrev I := Interval α

def Inside (q : Interval α) (x : α) := q.lo ≤ x ∧ x ≤ q.hi

def cut (l : α) : α → List (Interval α) → α
  | x, [] => x
  | x, q::qs => cut l (if l ≤ q.hi then min x q.hi else x) qs

theorem cut_bounds {l x : α} (h : l ≤ x) (xs : List (Interval α)) :
    l ≤ cut l x xs ∧ cut l x xs ≤ x ∧
    ∀ q ∈ xs, l ≤ q.hi → cut l x xs ≤ q.hi := by
  induction xs generalizing x with
  | nil => simp [cut,h]
  | cons q qs ih =>
    by_cases hq : l ≤ q.hi
    · simp only [cut, if_pos hq]
      obtain ⟨hl,hu,rest⟩ := ih (le_min h hq)
      refine ⟨hl,hu.trans (min_le_left _ _),?_⟩
      intro r hr hr'
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hu.trans (min_le_right _ _)
      · exact rest _ hr hr'
    · simp only [cut,if_neg hq]
      obtain ⟨hl,hu,rest⟩ := ih h
      refine ⟨hl,hu,?_⟩
      intro r hr hr'
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (hq hr').elim
      · exact rest _ hr hr'

theorem cut_common {l x t : α} (h : t ≤ x) (ht : ∀ q ∈ xs, t ≤ q.hi) :
    t ≤ cut l x (xs : List (Interval α)) := by
  induction xs generalizing x with
  | nil => exact h
  | cons q qs ih =>
    unfold cut
    apply ih
    · split
      · exact le_min h (ht q (by simp))
      · exact h
    · intro r hr
      exact ht r (by simp [hr])

def left (t : α) (xs : List (Interval α)) := xs.filter fun q => decide (q.hi < t)
def mid (t : α) (xs : List (Interval α)) := xs.filter fun q => decide (q.lo ≤ t ∧ t ≤ q.hi)
def right (t : α) (xs : List (Interval α)) := xs.filter fun q => decide (t < q.lo)

theorem split_perm (t : α) (xs : List (Interval α)) :
    (left t xs ++ mid t xs ++ right t xs).Perm xs := by
  induction xs with
  | nil => simp [left,mid,right]
  | cons q qs ih =>
    by_cases a : q.hi < t
    · have b : ¬ t < q.lo := not_lt.mpr (q.proper.trans a.le)
      simpa [left,mid,right,a,b,not_le.mpr a,List.append_assoc] using ih.cons q
    · by_cases b : t < q.lo
      · simpa [left,mid,right,a,b,not_le.mpr b] using List.perm_middle.trans (ih.cons q)
      · have ae := le_of_not_gt a
        have be := le_of_not_gt b
        simpa [left,mid,right,a,b,ae,be,List.append_assoc] using
          (List.perm_middle (a:=q) (l₁:=left t qs) (l₂:=mid t qs ++ right t qs)).trans
            (by simpa [List.append_assoc] using ih.cons q)


def Stamped (α : Type*) [LE α] := Interval α × α

def stamp (t : α) (qs : List (Interval α)) : List (Stamped α) :=
  qs.map (fun q => (q,t))

def choose (r : ℕ → ℕ) (d : ℕ) (q : Interval α) (qs : List (Interval α)) :=
  ((q::qs)[r d % (qs.length+1)]?).getD q

theorem choose_mem (r : ℕ → ℕ) (d : ℕ) (q : Interval α) (qs : List (Interval α)) :
    choose r d q qs ∈ q::qs := by
  unfold choose
  rw [List.getElem?_eq_getElem (by simp; exact Nat.mod_lt _ (by omega))]
  simp [List.getElem_mem]

def pivot (p : Interval α) (xs : List (Interval α)) := cut p.lo p.hi xs

theorem pivot_inside (p : Interval α) (xs : List (Interval α)) : Inside p (pivot p xs) :=
  ⟨(cut_bounds p.proper xs).1,(cut_bounds p.proper xs).2.1⟩

theorem smaller {p : Interval α} {xs : List (Interval α)} (hp : p ∈ xs) :
    (left (pivot p xs) xs).length < xs.length ∧ (right (pivot p xs) xs).length < xs.length := by
  let t := pivot p xs
  have hm : p ∈ mid t xs := by simpa [mid,t,Inside, List.mem_filter, hp] using pivot_inside p xs
  have hpos : 0 < (mid t xs).length := List.length_pos_iff.mpr (by rintro h; simp [h] at hm)
  have h := (split_perm t xs).length_eq
  simp only [List.length_append] at h
  change (left t xs).length < xs.length ∧ (right t xs).length < xs.length
  omega

/-- Each depth takes a random index from the supplied tape. The two
recursive calls use independently indexed binary-tree nodes. -/
def run (r : ℕ → ℕ) (d : ℕ) (xs : List (Interval α)) : List (Stamped α) × ℕ :=
  match xs with
  | [] => ([],0)
  | q::qs =>
    let p := choose r d q qs
    let t := pivot p (q::qs)
    let L := run r (2*d+1) (left t (q::qs))
    let R := run r (2*d+2) (right t (q::qs))
    (L.1 ++ stamp t (mid t (q::qs)) ++ R.1, (q::qs).length + L.2 + R.2)
termination_by xs.length
decreasing_by
  · exact (smaller (choose_mem r d q qs)).1
  · exact (smaller (choose_mem r d q qs)).2

def Valid (xs : List (Interval α)) (out : List (Stamped α)) :=
  (out.map Prod.fst).Perm xs ∧
  (∀ a ∈ out, Inside a.1 a.2) ∧ out.Pairwise (fun a b => a.2 ≤ b.2)

private theorem side_left {t : α} {a : Stamped α} {xs : List (Interval α)}
    (h : Valid (left t xs) out) (ha : a ∈ out) : a.2 ≤ t := by
  have e : a.1 ∈ left t xs := h.1.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have he : a.1.hi < t := of_decide_eq_true (List.mem_filter.mp e).2
  exact (h.2.1 a ha).2.trans he.le

private theorem side_right {t : α} {a : Stamped α} {xs : List (Interval α)}
    (h : Valid (right t xs) out) (ha : a ∈ out) : t ≤ a.2 := by
  have e : a.1 ∈ right t xs := h.1.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have he : t < a.1.lo := of_decide_eq_true (List.mem_filter.mp e).2
  exact he.le.trans (h.2.1 a ha).1

private theorem stamp_valid (t : α) (xs : List (Interval α)) :
    Valid (mid t xs) (stamp t (mid t xs)) := by
  constructor
  · simp [stamp,List.map_map,Function.comp_def]
  · constructor
    · intro a ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      change q.lo ≤ t ∧ t ≤ q.hi
      exact of_decide_eq_true (List.mem_filter.mp hq).2
    · rw [stamp,List.pairwise_map]
      exact List.pairwise_of_forall (fun _ _ => le_rfl)

private theorem join_valid (t : α) (xs : List (Interval α)) {L R : List (Stamped α)}
    (a : Valid (left t xs) L) (b : Valid (right t xs) R) :
    Valid xs (L ++ stamp t (mid t xs) ++ R) := by
  have m := stamp_valid t xs
  have s (p : Stamped α) (hp : p ∈ stamp t (mid t xs)) : p.2 = t := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    rfl
  constructor
  · simp only [List.map_append]
    exact ((a.1.append m.1).append b.1).trans (split_perm t xs)
  · constructor
    · intro u hu
      simp only [List.mem_append] at hu
      rcases hu with (h|h)|h
      · exact a.2.1 u h
      · exact m.2.1 u h
      · exact b.2.1 u h
    · rw [List.pairwise_append,List.pairwise_append]
      refine ⟨⟨a.2.2,m.2.2,?_⟩,b.2.2,?_⟩
      · intro p hp q hq
        rw [s q hq]
        exact side_left a hp
      · intro p hp q hq
        apply le_trans _ (side_right b hq)
        rcases List.mem_append.mp hp with h|h
        · exact side_left a h
        · exact (s p h).le

theorem correct (r : ℕ → ℕ) (d : ℕ) (xs : List (Interval α)) : Valid xs (run r d xs).1 := by
  rw [run.eq_def]
  split
  · exact ⟨.nil,by simp,List.Pairwise.nil⟩
  · next q qs =>
    exact join_valid _ _ (correct r (2*d+1) _) (correct r (2*d+2) _)
termination_by xs.length
decreasing_by all_goals subst_vars; first | exact (smaller (choose_mem r d _ _)).1 | exact (smaller (choose_mem r d _ _)).2

end CLRS.Quick.Fuzzy
