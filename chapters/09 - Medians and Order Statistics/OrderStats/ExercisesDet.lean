import OrderStats.DetCost
import OrderStats.ExercisesClosest
import OrderStats.ExercisesQuantiles
import OrderStats.ExercisesSort
import OrderStats.ExercisesMedian

/-! # Instantiating the selection exercises with groups of five -/
namespace CLRS.OrderStats.Exercises
variable {α : Type*} [LinearOrder α]

theorem rank_eq (xs : List α) (x : α) (r : ℕ) :
    Det.IsRank xs r x ↔ IsRank x xs r := by
  have E : Det.countLE x xs = (LT xs x).length + (EQ xs x).length := by
    induction xs with
    | nil => simp [Det.countLE,LT,EQ]
    | cons y ys ih =>
      rcases lt_trichotomy y x with h|rfl|h
      · simp [Det.countLE,LT,EQ,h,h.le,h.ne] at *
        omega
      · simp [Det.countLE,LT,EQ] at *
        omega
      · simp [Det.countLE,LT,EQ,not_le.mpr h,not_lt.mpr h.le,h.ne'] at *
        omega
  unfold Det.IsRank IsRank
  rw [E,Det.countLT,List.countP_eq_length_filter]
  rfl

def detSelector (α : Type*) [LinearOrder α] : Selector α where
  run := Det.select 5
  valid xs i hi := by
    obtain ⟨x,hx,H⟩ := (Det.select_five xs hi).1
    exact ⟨x,hx,(rank_eq _ _ _).mp H⟩

def quicksort (xs : List α) := medianSort (detSelector α) xs

theorem quicksort_spec (xs : List α) :
    (quicksort xs).1.Perm xs ∧ (quicksort xs).1.Pairwise (· ≤ ·) ∧
      (quicksort xs).2 ≤ xs.length * Nat.log 2 xs.length :=
  ⟨(medianSort_spec _ _).1,(medianSort_spec _ _).2,medianSort_bound _ _⟩

def selectQuantiles (xs : List α) (k : ℕ) := quantiles (detSelector α) xs k

noncomputable def optimalPipeline (ys : List ℝ) : Option ℝ := pipeline (detSelector ℝ) ys

theorem optimalPipeline_spec (ys : List ℝ) (hy : 0 < ys.length) :
    ∃ m, optimalPipeline ys = some m ∧ ∀ t, distance m ys ≤ distance t ys :=
  pipeline_select _ _ hy

theorem pipeline_linear_charge (ys : List ℝ) (hy : 0 < ys.length) :
    (Det.run 5 ys (ys.length/2)).2 ≤ 200 * ys.length :=
  (Det.select_five ys (by omega)).2

noncomputable def closestMedian (ys : List ℝ) (k : ℕ) (hk : 0 < k) (hle : k ≤ ys.length) :=
  closest (detSelector ℝ) (detSelector DistKey) ys k hk hle

theorem closest_linear_charge (ys : List ℝ) (k : ℕ) (hk : 0 < k) (hle : k ≤ ys.length) :
    let m := ((detSelector ℝ).cut ys (ys.length/2) (by omega)).pivot
    (Det.run 5 ys (ys.length/2)).2 + (Det.run 5 (ys.map (decorate m)) (k-1)).2 ≤ 400*ys.length := by
  intro m
  have h₁ := (Det.select_five ys (by omega : ys.length/2 < ys.length)).2
  have h₂ := (Det.select_five (ys.map (decorate m)) (by simp; omega :
    k-1 < (ys.map (decorate m)).length)).2
  simp only [List.length_map] at h₂
  omega

private theorem rank_of_split {x : α} {lo hi : List α} (hm : x ∈ lo)
    (hlo : ∀ a ∈ lo, a ≤ x) (hhi : ∀ a ∈ hi, x ≤ a) :
    Det.IsRank (lo ++ hi) (lo.length - 1) x := by
  have ltLo : Det.countLT x lo < lo.length :=
    List.countP_lt_length_iff.mpr ⟨x, hm, by simp⟩
  have ltHi : Det.countLT x hi = 0 := List.countP_eq_zero.mpr fun a ha => by
    simpa using not_lt.mpr (hhi a ha)
  have leLo : Det.countLE x lo = lo.length := List.countP_eq_length.mpr fun a ha => by
    simpa using hlo a ha
  unfold Det.IsRank Det.countLT Det.countLE at *
  simp only [List.countP_append, ltHi, leLo, Nat.add_zero]
  omega

/-- The returned key has zero-based rank n-1 in the combined arrays. -/
theorem lower_median_rank (A B : ℕ → α) {n : ℕ} (hn : 0 < n)
    (ha : SortedOn A n) (hb : SortedOn B n) :
    Det.IsRank (List.ofFn (fun j : Fin n => A j) ++ List.ofFn (fun j : Fin n => B j))
      (n-1) (lowerMedian A B n).1 := by
  let i := (cut A B n).1
  let xs := List.ofFn (fun j : Fin n => A j)
  let ys := List.ofFn (fun j : Fin n => B j)
  let x := (lowerMedian A B n).1
  have ⟨hi, hAB, hBA⟩ := cut_spec A B n
  have ⟨alo,blo,ahi,bhi,hm⟩ := medianAt_spec A B hn ha hb hi hAB hBA
  let lo := xs.take i ++ ys.take (n-i)
  let hiList := xs.drop i ++ ys.drop (n-i)
  have take_mem (C : ℕ → α) (k : ℕ) {a : α}
      (h : a ∈ (List.ofFn (fun j : Fin n => C j)).take k) :
      ∃ j < k, C j = a := by
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp h
    have hjk : j < k ∧ j < n := by simpa [List.length_take] using hj
    refine ⟨j,hjk.1,?_⟩
    simpa only [List.getElem_take,List.getElem_ofFn] using e
  have drop_mem (C : ℕ → α) (k : ℕ) {a : α}
      (h : a ∈ (List.ofFn (fun j : Fin n => C j)).drop k) :
      ∃ j, k ≤ j ∧ j < n ∧ C j = a := by
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_drop,List.length_ofFn] at hj
    exact ⟨k+j,by omega,by omega,by simpa only [List.getElem_drop,List.getElem_ofFn] using e⟩
  have from_take (C : ℕ → α) {k j : ℕ} (hj : j < k) (hjn : j < n) :
      C j ∈ (List.ofFn (fun t : Fin n => C t)).take k := by
    apply List.mem_iff_getElem.mpr
    refine ⟨j,by simp [List.length_take,hj,hjn],?_⟩
    simp only [List.getElem_take,List.getElem_ofFn]
  have hmem : x ∈ lo := by
    apply List.mem_append.mpr
    rcases hm with ⟨h,e⟩|⟨h,e⟩
    · change x = A (i-1) at e
      exact Or.inl (e.symm ▸ from_take A (by omega : i-1 < i) (by omega))
    · change x = B (n-i-1) at e
      exact Or.inr (e.symm ▸ from_take B (by omega : n-i-1 < n-i) (by omega))
  have hl (a : α) (h : a ∈ lo) : a ≤ x := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨j,hj,rfl⟩ := take_mem A i h
      exact alo j hj
    · obtain ⟨j,hj,rfl⟩ := take_mem B (n-i) h
      exact blo j hj
  have hr (a : α) (h : a ∈ hiList) : x ≤ a := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨j,hj,hjn,rfl⟩ := drop_mem A i h
      exact ahi j hj hjn
    · obtain ⟨j,hj,hjn,rfl⟩ := drop_mem B (n-i) h
      exact bhi j hj hjn
  have hp : (lo ++ hiList).Perm (xs ++ ys) := by
    have swap : (ys.take (n-i) ++ xs.drop i).Perm (xs.drop i ++ ys.take (n-i)) :=
      List.perm_append_comm
    have H := (swap.append_left (xs.take i)).append_right (ys.drop (n-i))
    simpa [lo,hiList,List.append_assoc,← List.append_assoc (xs.take i) (xs.drop i),
      List.take_append_drop] using H
  have hlen : lo.length = n := by
    have hni : n-i ≤ n := Nat.sub_le _ _
    simp [lo,xs,ys,List.length_take,min_eq_left hi,min_eq_left hni]
    omega
  have H := rank_of_split hmem hl hr
  rw [hlen] at H
  exact (Det.rank_perm hp).mp H

end CLRS.OrderStats.Exercises
