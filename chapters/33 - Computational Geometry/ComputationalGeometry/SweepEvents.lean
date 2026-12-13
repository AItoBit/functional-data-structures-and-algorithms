import ComputationalGeometry.Sweep
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.ComputationalGeometry.Sweep

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Event (K : Type) [LT K] where
  segment : Segment K
  start : Bool

def Event.point (e : Event K) : Point K :=
  if e.start then e.segment.left else e.segment.right

def Event.phase (e : Event K) : ℕ := if e.start then 0 else 1

/-- Left endpoints precede right endpoints at equal x; y resolves the next tie. -/
def Event.le (a b : Event K) : Bool :=
  if a.point.1 = b.point.1 then
    if a.phase = b.phase then decide (a.point.2 ≤ b.point.2) else decide (a.phase < b.phase)
  else decide (a.point.1 < b.point.1)

def eventSchedule (ss : List (Segment K)) : List (Event K) :=
  (ss.flatMap fun s => [⟨s,true⟩,⟨s,false⟩]).mergeSort Event.le

theorem eventSchedule_segment {ss : List (Segment K)} {e : Event K}
    (h : e ∈ eventSchedule ss) : e.segment ∈ ss := by
  simp only [eventSchedule,List.mem_mergeSort,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain ⟨s,hs,rfl | rfl⟩ := h <;> exact hs

theorem length_eventSchedule (ss : List (Segment K)) : (eventSchedule ss).length = 2*ss.length := by
  rw [eventSchedule,List.length_mergeSort]
  induction ss with
  | nil => simp
  | cons s rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

/-- The active order after this event and the new neighbor pairs to test. -/
structure Plan (K : Type) [LT K] where
  active : List (Segment K)
  checks : List (Segment K × Segment K)

def bridge (as bs : List (Segment K)) : List (Segment K × Segment K) :=
  match as.getLast?, bs.head? with
  | some a, some b => [(a,b)]
  | _, _ => []

theorem bridge_mem {as bs : List (Segment K)} {a b : Segment K}
    (hm : (a,b) ∈ bridge as bs) : a ∈ as ∧ b ∈ bs := by
  unfold bridge at hm
  split at hm
  · rename_i x y hx hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    exact ⟨List.mem_of_getLast? hx,List.mem_of_mem_head? (by simpa [hy])⟩
  · simp at hm

theorem bridge_length (as bs : List (Segment K)) : (bridge as bs).length ≤ 1 := by
  unfold bridge
  split <;> simp

/-- Textbook local update, with a linear-time list instead of a balanced tree.
Insertions test the entrant's two neighbors; deletions test the closing gap. -/
def plan (e : Event K) (active : List (Segment K)) : Plan K :=
  let s := e.segment
  if e.start then
    let pred := fun a : Segment K => decide (a.height e.point.1 ≤ s.height e.point.1)
    let before := active.takeWhile pred
    let after := active.dropWhile pred
    ⟨before++s::after,bridge before [s]++bridge [s] after⟩
  else
    let pred := fun a : Segment K => decide (a ≠ s)
    let before := active.takeWhile pred
    let after := (active.dropWhile pred).drop 1
    ⟨before++after,bridge before after⟩

private theorem mem_takeWhile_in {q : List (Segment K)} {p : Segment K → Bool} {s : Segment K}
    (h : s ∈ q.takeWhile p) : s ∈ q :=
  List.Sublist.subset (List.takeWhile_sublist _) h

private theorem mem_dropWhile_in {q : List (Segment K)} {p : Segment K → Bool} {s : Segment K}
    (h : s ∈ q.dropWhile p) : s ∈ q :=
  List.Sublist.subset (List.dropWhile_sublist _) h

theorem plan_sub (e : Event K) (old : List (Segment K)) (ss : List (Segment K))
    (sub : ∀ a ∈ old, a ∈ ss) (ev : e.segment ∈ ss) : ∀ a ∈ (plan e old).active, a ∈ ss := by
  intro a h
  unfold plan at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with l | r
    · exact sub a (mem_takeWhile_in l)
    · rcases List.mem_cons.mp r with rfl | r
      · exact ev
      · exact sub a (mem_dropWhile_in r)
  · rcases List.mem_append.mp h with l | r
    · exact sub a (mem_takeWhile_in l)
    · exact sub a (mem_dropWhile_in (List.mem_of_mem_drop r))

theorem plan_checks (e : Event K) (old : List (Segment K)) (ss : List (Segment K))
    (sub : ∀ a ∈ old, a ∈ ss) (ev : e.segment ∈ ss) {a b : Segment K}
    (h : (a,b) ∈ (plan e old).checks) : a ∈ ss ∧ b ∈ ss := by
  unfold plan at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with l | r
    · obtain ⟨ha,hb⟩ := bridge_mem l
      exact ⟨sub a (mem_takeWhile_in ha), (List.mem_singleton.mp hb) ▸ ev⟩
    · obtain ⟨ha,hb⟩ := bridge_mem r
      exact ⟨(List.mem_singleton.mp ha) ▸ ev,sub b (mem_dropWhile_in hb)⟩
  · obtain ⟨ha,hb⟩ := bridge_mem h
    exact ⟨sub a (mem_takeWhile_in ha),sub b (mem_dropWhile_in (List.mem_of_mem_drop hb))⟩

theorem plan_cost (e : Event K) (old : List (Segment K)) :
    (plan e old).checks.length ≤ (if e.start then 2 else 1) := by
  unfold plan
  dsimp only
  split
  · rw [List.length_append]
    exact Nat.add_le_add (bridge_length _ _) (bridge_length _ _)
  · exact bridge_length _ _

def certifies (p : Segment K × Segment K) : Bool :=
  decide (p.1 ≠ p.2) && meetTest p.1 p.2

def runEvents : List (Event K) → List (Segment K) → Bool
  | [], _ => false
  | e::es, old =>
    let update := plan e old
    if update.checks.any certifies then true else runEvents es update.active

def anyEventsIntersect (ss : List (Segment K)) : Bool := runEvents (eventSchedule ss) []

theorem runEvents_sound (events : List (Event K)) (old ss : List (Segment K))
    (sub : ∀ a ∈ old, a ∈ ss) (ev : ∀ e ∈ events, e.segment ∈ ss)
    (h : runEvents events old = true) : HasIntersection ss := by
  induction events generalizing old with
  | nil => simp [runEvents] at h
  | cons e es ih =>
    have e_mem := ev e List.mem_cons_self
    rw [runEvents] at h
    try dsimp only at h
    split at h
    · rename_i check
      obtain ⟨⟨a,b⟩,hm,hc⟩ := List.any_eq_true.mp check
      obtain ⟨ha,hb⟩ := plan_checks e old ss sub e_mem hm
      obtain ⟨ne,meet⟩ : a ≠ b ∧ Meet a b := by
        simpa [certifies,meetTest_correct] using hc
      exact ⟨a,ha,b,hb,ne,meet⟩
    · exact ih _ (plan_sub e old ss sub e_mem) (fun u hu => ev u (List.mem_cons_of_mem _ hu)) h

theorem anyEventsIntersect_sound (ss : List (Segment K)) :
    anyEventsIntersect ss = true → HasIntersection ss :=
  runEvents_sound _ _ ss (by simp) (fun _ => eventSchedule_segment)

def plannedComparisons : List (Event K) → List (Segment K) → ℕ
  | [], _ => 0
  | e::es, old =>
    let update := plan e old
    update.checks.length + plannedComparisons es update.active

def eventBudget (events : List (Event K)) : ℕ :=
  (events.map fun e => if e.start then 2 else 1).sum

theorem plannedComparisons_bound (events : List (Event K)) (old : List (Segment K)) :
    plannedComparisons events old ≤ eventBudget events := by
  induction events generalizing old with
  | nil => simp [plannedComparisons,eventBudget]
  | cons e es ih =>
    exact Nat.add_le_add (plan_cost e old) (ih _)

theorem eventSchedule_budget (ss : List (Segment K)) :
    eventBudget (eventSchedule ss) = 3*ss.length := by
  unfold eventBudget eventSchedule
  have p := List.mergeSort_perm
    (ss.flatMap fun s => [⟨s,true⟩,⟨s,false⟩] : List (Event K)) Event.le
  rw [(p.map (fun e => if e.start then (2 : ℕ) else 1)).sum_eq]
  clear p
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,List.length_cons,if_true,Bool.false_eq_true,if_false] at *
    omega

/-- Exercise 33.2-3's proposed modification, collecting reports without reordering
    the status at intersections. -/
def reportEvents : List (Event K) → List (Segment K) → List (Segment K × Segment K)
  | [], _ => []
  | e::es, old =>
    let update := plan e old
    update.checks.filter certifies ++ reportEvents es update.active

end CLRS.ComputationalGeometry.Sweep
