import DynamicProgramming.Bitonic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.DynamicProgramming.Bitonic

/-- A strictly decreasing route read backward from its endpoint to vertex 0. -/
inductive Down : List ℕ → Prop where
  | origin : Down [0]
  | prepend : Down (x :: xs) → x < y → Down (y :: x :: xs)

theorem Down.ne_empty {xs : List ℕ} (h : Down xs) : xs ≠ [] := by cases h <;> simp

theorem Down.head_mem {xs : List ℕ} (h : Down xs) : xs.headD 0 ∈ xs := by cases h <;> simp

theorem Down.bound {xs : List ℕ} (h : Down xs) (i : ℕ) (hi : i ∈ xs) :
    i ≤ xs.headD 0 := by
  induction h with
  | origin => simpa using hi
  | prepend h hl ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    · exact (ih hi).trans (Nat.le_of_lt hl)

theorem Down.push {xs : List ℕ} (h : Down xs) (y : ℕ) (hy : xs.headD 0 < y) : Down (y::xs) := by
  cases xs with
  | nil => exact (h.ne_empty rfl).elim
  | cons x xs => exact .prepend h hy

theorem Down.zero_only {xs : List ℕ} (h : Down xs) (hz : ∀ i ∈ xs, i = 0) : xs = [0] := by
  cases h with
  | origin => rfl
  | @prepend x xs y h hl =>
    have hy := hz y (by simp)
    omega

def armWeight [AddMonoid W] (d : ℕ → ℕ → W) : List ℕ → W
  | y :: x :: xs => armWeight d (x :: xs) + d x y
  | _ => 0

theorem armWeight_prepend [AddMonoid W] (d : ℕ → ℕ → W) (x : ℕ) (xs : List ℕ) (h : Down xs) :
    armWeight d (x::xs) = armWeight d xs + d (xs.headD 0) x := by
  cases xs with
  | nil => exact (h.ne_empty rfl).elim
  | cons y ys => rfl

theorem arms_down [AddCommMonoid W] {d : ℕ → ℕ → W} {i j : ℕ} {p v} (h : Trace d i j p v) :
    Down (arms p).1 ∧ Down (arms p).2 := by
  induction h with
  | start => exact ⟨.origin,.prepend .origin (by decide)⟩
  | extend _ ih => exact ⟨ih.1, ih.2.push _ (Nat.lt_succ_self _)⟩
  | turn h ih =>
    have e := arm_ends h
    exact ⟨ih.2, ih.1.push _ (by have := h.ordered; omega)⟩

theorem arms_weight [AddCommMonoid W] {d : ℕ → ℕ → W} {i j : ℕ} {p v} (h : Trace d i j p v) :
    armWeight d (arms p).1 + armWeight d (arms p).2 = v := by
  induction h with
  | start => simp [arms, armWeight]
  | @extend i j p v h ih =>
    have e := arm_ends h
    have dd := (arms_down h).2
    change armWeight d (arms p).1 + armWeight d (((arms p).2.headD 0 + 1) :: (arms p).2) = _
    rw [armWeight_prepend _ _ _ dd, e.2, ← add_assoc, ih]
  | @turn i j p v h ih =>
    have e := arm_ends h
    have dd := (arms_down h).1
    change armWeight d (arms p).2 + armWeight d (((arms p).2.headD 0 + 1) :: (arms p).1) = _
    rw [armWeight_prepend _ _ _ dd, e.1, e.2, ← add_assoc,
      add_comm (armWeight d (arms p).2) (armWeight d (arms p).1), ih]

theorem cover_bound {a b : List ℕ} {j x : ℕ}
    (h : (a ++ b).Perm (0 :: List.range (j+1))) (hx : x ∈ a ∨ x ∈ b) : x ≤ j := by
  have hm := h.mem_iff.mp (List.mem_append.mpr hx)
  rcases List.mem_cons.mp hm with rfl | hx
  · exact Nat.zero_le _
  · exact Nat.le_of_lt_succ (List.mem_range.mp hx)

theorem cover_disjoint {a b : List ℕ} {j x : ℕ}
    (h : (a ++ b).Perm (0 :: List.range (j+1))) (pos : 0 < x)
    (ha : x ∈ a) (hb : x ∈ b) : False := by
  have hp := h.filter (· != 0)
  have hn : ((0 :: List.range (j+1)).filter (· != 0)).Nodup := by
    simpa [List.filter_cons] using List.nodup_range.filter (· != 0)
  have hs := hp.nodup_iff.mpr hn
  rw [List.filter_append] at hs
  have hm := (List.nodup_append.mp hs).2.2
  exact hm (List.mem_filter.mpr ⟨ha,by simp [Nat.ne_of_gt pos]⟩)
    (List.mem_filter.mpr ⟨hb,by simp [Nat.ne_of_gt pos]⟩)

theorem remove_last_rank {a b : List ℕ} {j : ℕ}
    (h : (a ++ (j+1) :: b).Perm (0 :: List.range (j+2))) :
    (a ++ b).Perm (0 :: List.range (j+1)) := by
  have move : (0 :: List.range (j+2)).Perm ((j+1) :: 0 :: List.range (j+1)) := by
    rw [List.range_succ, ← List.cons_append]
    simpa using (List.perm_middle (a:=j+1) (l₁:=0 :: List.range (j+1)) (l₂:=[]))
  exact List.Perm.cons_inv (List.perm_middle.symm.trans (h.trans move))

/-- Every literal bitonic pair of paths appears in the recurrence.
The convention puts the largest endpoint in the second path. -/
theorem arms_complete [Add W] (d : ℕ → ℕ → W) (j : ℕ) (hj : 0 < j) (a b : List ℕ)
    (da : Down a) (db : Down b) (last : b.headD 0 = j) (lt : a.headD 0 < j)
    (cover : (a ++ b).Perm (0 :: List.range (j+1))) :
    ∃ p v, Trace d (a.headD 0) j p v ∧ arms p = (a,b) := by
  induction j generalizing a b with
  | zero => omega
  | succ k ih =>
    cases db with
    | origin => simp at last
    | @prepend x xs y down before =>
      have ye : y = k+1 := last
      subst y
      have h := remove_last_rank cover
      by_cases zero : k = 0
      · subst k
        have ea := da.zero_only (fun i hi => by have := cover_bound h (Or.inl hi); omega)
        have eb := down.zero_only (fun i hi => by have := cover_bound h (Or.inr hi); omega)
        rw [ea,eb]
        exact ⟨.start,_,.start,rfl⟩
      · have hk : 0 < k := Nat.pos_of_ne_zero zero
        have present : k ∈ a ∨ k ∈ x :: xs :=
          List.mem_append.mp (h.mem_iff.mpr (by simp [List.mem_range]))
        rcases present with ha | hb
        · have e : a.headD 0 = k :=
            le_antisymm (cover_bound h (Or.inl da.head_mem)) (da.bound _ ha)
          have bcap : (x :: xs).headD 0 < k := by
            have hb := cover_bound h (Or.inr down.head_mem)
            refine lt_of_le_of_ne hb (fun eq => ?_)
            exact cover_disjoint h hk ha (eq ▸ down.head_mem)
          obtain ⟨p,v,hp,ep⟩ := ih hk (x::xs) a down da e bcap (List.perm_append_comm.trans h)
          exact ⟨.turn p,_,(by simpa only [e] using Trace.turn hp),by simp [arms,ep,← List.headD_eq_head?_getD,e]⟩
        · have e : (x :: xs).headD 0 = k :=
            le_antisymm (cover_bound h (Or.inr down.head_mem)) (down.bound _ hb)
          have acap : a.headD 0 < k := by
            have ha := cover_bound h (Or.inl da.head_mem)
            refine lt_of_le_of_ne ha (fun eq => ?_)
            exact cover_disjoint h hk (eq ▸ da.head_mem) hb
          obtain ⟨p,v,hp,ep⟩ := ih hk a (x::xs) da down e acap h
          exact ⟨.extend p,_,Trace.extend hp,by simp [arms,ep,← List.headD_eq_head?_getD,e]⟩

def Tour (j : ℕ) (a b : List ℕ) :=
  Down a ∧ Down b ∧ b.headD 0 = j ∧ a.headD 0 < j ∧
    (a ++ b).Perm (0 :: List.range (j+1))

def tourWeight [AddCommMonoid W] (d : ℕ → ℕ → W) (j : ℕ) (a b : List ℕ) :=
  armWeight d a + armWeight d b + d (a.headD 0) j

theorem tour_optimal [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (d : ℕ → ℕ → W) (m : ℕ) :
    ∃ c, solve d m = some c ∧ Tour (m+1) (arms c.plan).1 (arms c.plan).2 ∧
      c.score = tourWeight d (m+1) (arms c.plan).1 (arms c.plan).2 ∧
      ∀ a b, Tour (m+1) a b → c.score ≤ tourWeight d (m+1) a b := by
  obtain ⟨c,v,h,hp,hc,least⟩ := solve_spec d m
  have ⟨da,db⟩ := arms_down hp
  have ⟨i,j⟩ := arm_ends hp
  refine ⟨c,h,⟨da,db,j,i.symm ▸ hp.ordered,arms_cover hp⟩,?_⟩
  refine ⟨by rw [tourWeight,arms_weight hp,i,hc],?_⟩
  rintro a b ⟨da,db,eb,lt,per⟩
  obtain ⟨p,cost,ht,eq⟩ := arms_complete d (m+1) (by omega) a b da db eb lt per
  have hw := arms_weight ht
  rw [eq] at hw
  exact (least _ _ _ ht).trans_eq (by simp [tourWeight, hw])

end CLRS.DynamicProgramming.Bitonic
