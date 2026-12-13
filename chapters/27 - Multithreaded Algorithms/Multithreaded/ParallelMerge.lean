import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic

namespace CLRS.Multithreaded.ParallelMerge

def cut : ℕ → List α → Option (List α × α × List α)
  | 0, x :: xs => some ([],x,xs)
  | k+1, x :: xs => (cut k xs).map fun (l,p,r) => (x::l,p,r)
  | _, [] => none

theorem cut_spec {k : ℕ} {a l r : List α} {p : α} (e : cut k a = some (l,p,r)) :
    a = l ++ p::r ∧ l.length = k := by
  induction k generalizing a l r with
  | zero =>
    cases a with
    | nil => simp [cut] at e
    | cons x xs =>
      simp only [cut,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp
  | succ k ih =>
    cases a with
    | nil => simp [cut] at e
    | cons x xs =>
      cases h : cut k xs with
      | none => simp [cut,h] at e
      | some o =>
        obtain ⟨b,y,c⟩ := o
        simp only [cut,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        obtain ⟨eq,len⟩ := ih h
        simp [eq,len]

structure Split (α : Type) where
  leftA : List α
  leftB : List α
  pivot : α
  rightA : List α
  rightB : List α

def planOrdered [LinearOrder α] (a b : List α) : Option (Split α) :=
  (cut (a.length/2) a).map fun (l,p,r) =>
    ⟨l,b.filter (fun x => decide (x < p)),p,r,b.filter (fun x => !decide (x < p))⟩

def plan [LinearOrder α] (a b : List α) : Option (Split α) :=
  if a.length < b.length then planOrdered b a else planOrdered a b

def Split.contents (s : Split α) : List α :=
  (s.leftA ++ s.leftB) ++ s.pivot :: (s.rightA ++ s.rightB)

theorem planned_contents [LinearOrder α] {a b : List α} {s : Split α}
    (h : planOrdered a b = some s) : s.contents.Perm (a ++ b) := by
  cases e : cut (a.length/2) a with
  | none => simp [planOrdered,e] at h
  | some out =>
    obtain ⟨l,p,r⟩ := out
    simp only [planOrdered,e,Option.map_some,Option.some.injEq] at h
    change some (⟨l,b.filter (fun x => decide (x < p)),p,r,
      b.filter (fun x => !decide (x < p))⟩ : Split α) = some s at h
    obtain rfl := Option.some.inj h
    obtain ⟨seq,_⟩ := cut_spec e
    let low := b.filter (fun x => decide (x < p))
    let hi := b.filter (fun x => !decide (x < p))
    have perm : (low ++ hi).Perm b := List.filter_append_perm _ _
    have move := (List.perm_append_comm (l₁:=low) (l₂:=p::r)).append_left l |>.append_right hi
    rw [seq]
    change ((l ++ low) ++ p :: (r ++ hi)).Perm ((l ++ p :: r) ++ b)
    have moved : ((l ++ low) ++ p :: (r ++ hi)).Perm ((l ++ p :: r) ++ (low ++ hi)) := by
      simpa [List.append_assoc] using move
    exact moved.trans (perm.append_left (l ++ p :: r))

theorem plan_contents [LinearOrder α] {a b : List α} {s : Split α}
    (h : plan a b = some s) : s.contents.Perm (a ++ b) := by
  unfold plan at h
  split at h
  · exact (planned_contents h).trans List.perm_append_comm
  · exact planned_contents h

theorem plan_lengths [LinearOrder α] {a b : List α} {s : Split α}
    (h : plan a b = some s) :
    s.leftA.length+s.leftB.length+s.rightA.length+s.rightB.length+1 = a.length+b.length := by
  have p := (plan_contents h).length_eq
  simp only [Split.contents,List.length_append,List.length_cons] at p
  omega

theorem ordered_balance [LinearOrder α] {a b : List α} {s : Split α}
    (h : planOrdered a b = some s) (sizes : b.length ≤ a.length) :
    4*(s.leftA.length+s.leftB.length) ≤ 3*(a.length+b.length) ∧
    4*(s.rightA.length+s.rightB.length) ≤ 3*(a.length+b.length) := by
  cases e : cut (a.length/2) a with
  | none => simp [planOrdered,e] at h
  | some out =>
    obtain ⟨l,p,r⟩ := out
    simp only [planOrdered,e,Option.map_some,Option.some.injEq] at h
    have hs : (⟨l,b.filter (fun x => decide (x < p)),p,r,
      b.filter (fun x => !decide (x < p))⟩ : Split α) = s := Option.some.inj h
    subst s
    obtain ⟨seq,k⟩ := cut_spec e
    have length := congrArg List.length seq
    simp only [List.length_append,List.length_cons] at length
    have low := List.length_filter_le (p := fun x => decide (x < p)) b
    have high := List.length_filter_le (p := fun x => !decide (x < p)) b
    dsimp
    omega

theorem plan_balance [LinearOrder α] {a b : List α} {s : Split α}
    (h : plan a b = some s) :
    4*(s.leftA.length+s.leftB.length) ≤ 3*(a.length+b.length) ∧
    4*(s.rightA.length+s.rightB.length) ≤ 3*(a.length+b.length) := by
  unfold plan at h
  split at h
  · rename_i shorter
    rw [Nat.add_comm a.length b.length]
    exact ordered_balance h (Nat.le_of_lt shorter)
  · rename_i longer
    exact ordered_balance h (Nat.le_of_not_gt longer)

def Split.SortedParts [LinearOrder α] (s : Split α) : Prop :=
  s.leftA.Pairwise (· ≤ ·) ∧ s.leftB.Pairwise (· ≤ ·) ∧
  s.rightA.Pairwise (· ≤ ·) ∧ s.rightB.Pairwise (· ≤ ·) ∧
  (∀ x ∈ s.leftA++s.leftB, x ≤ s.pivot) ∧
  (∀ x ∈ s.rightA++s.rightB, s.pivot ≤ x)

theorem ordered_parts [LinearOrder α] {a b : List α} {s : Split α}
    (h : planOrdered a b = some s) (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    s.SortedParts := by
  cases e : cut (a.length/2) a with
  | none => simp [planOrdered,e] at h
  | some o =>
    obtain ⟨l,p,r⟩ := o
    simp only [planOrdered,e,Option.map_some,Option.some.injEq] at h
    change some (⟨l,b.filter (fun x => decide (x < p)),p,r,
      b.filter (fun x => !decide (x < p))⟩ : Split α) = some s at h
    obtain rfl := Option.some.inj h
    obtain ⟨seq,_⟩ := cut_spec e
    rw [seq,List.pairwise_append,List.pairwise_cons] at ha
    obtain ⟨hl,⟨pr,hr⟩,lr⟩ := ha
    refine ⟨hl,hb.sublist List.filter_sublist,hr,hb.sublist List.filter_sublist,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact lr x hx p (by simp)
      · exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hx).2)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact pr x hx
      · have no : ¬ x < p := by simpa using (List.mem_filter.mp hx).2
        exact le_of_not_gt no

theorem plan_sorted [LinearOrder α] {a b : List α} {s : Split α}
    (h : plan a b = some s) (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    s.SortedParts := by
  unfold plan at h
  split at h
  · exact ordered_parts h hb ha
  · exact ordered_parts h ha hb

/-- Smaller subproblems may run concurrently. The reference uses list
partitioning to find the pivot's two output ranges. -/
def merge [LinearOrder α] (a b : List α) : List α :=
  match h : plan a b with
  | none => List.merge a b
  | some s =>
    merge s.leftA s.leftB ++ s.pivot :: merge s.rightA s.rightB
termination_by a.length+b.length
decreasing_by all_goals have len := plan_lengths h; omega

theorem merge_perm [LinearOrder α] (a b : List α) : (merge a b).Perm (a++b) := by
  rw [merge]
  split
  · exact List.merge_perm_append _
  · rename_i s h
    have len := plan_lengths h
    exact (((merge_perm s.leftA s.leftB).append ((merge_perm s.rightA s.rightB).cons _))).trans
      (plan_contents h)
termination_by a.length+b.length
decreasing_by all_goals omega

theorem merge_sorted [LinearOrder α] (a b : List α)
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) : (merge a b).Pairwise (· ≤ ·) := by
  rw [merge]
  split
  · exact List.Sorted.merge ha hb
  · rename_i s h
    have len := plan_lengths h
    obtain ⟨al,bl,ar,br,lp,pr⟩ := plan_sorted h ha hb
    have l := merge_sorted s.leftA s.leftB al bl
    have r := merge_sorted s.rightA s.rightB ar br
    have ll : ∀ x ∈ merge s.leftA s.leftB, x ≤ s.pivot := fun x hx =>
      lp x ((merge_perm _ _).mem_iff.mp hx)
    have rr : ∀ x ∈ merge s.rightA s.rightB, s.pivot ≤ x := fun x hx =>
      pr x ((merge_perm _ _).mem_iff.mp hx)
    rw [List.pairwise_append,List.pairwise_cons]
    refine ⟨l,⟨rr,r⟩,?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ll x hx
    · exact (ll x hx).trans (rr y hy)
termination_by a.length+b.length
decreasing_by all_goals omega

def sort [LinearOrder α] (xs : List α) : List α :=
  if 1 < xs.length then
    merge (sort (xs.take (xs.length/2))) (sort (xs.drop (xs.length/2)))
  else xs
termination_by xs.length
decreasing_by all_goals simp; omega

theorem sort_perm [LinearOrder α] (xs : List α) : (sort xs).Perm xs := by
  rw [sort]
  split
  · exact (merge_perm _ _).trans (by simpa using
      (sort_perm (xs.take (xs.length/2))).append (sort_perm (xs.drop (xs.length/2))))
  · exact .refl _
termination_by xs.length
decreasing_by all_goals simp; omega

theorem sort_sorted [LinearOrder α] (xs : List α) : (sort xs).Pairwise (· ≤ ·) := by
  rw [sort]
  split
  · exact merge_sorted _ _ (sort_sorted _) (sort_sorted _)
  · rename_i h
    cases xs with
    | nil => simp
    | cons a xs =>
      have len : (a::xs).length ≤ 1 := Nat.le_of_not_gt h
      have e : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst xs
      simp
termination_by xs.length
decreasing_by all_goals simp; omega

end CLRS.Multithreaded.ParallelMerge
