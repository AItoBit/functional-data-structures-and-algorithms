import Greedy.HallQueue

namespace CLRS.Greedy.Activity.Halls

theorem heapRun_spec (q : QueueState) (xs : List Job)
    (ok : OK q) (good : Good q.view) (whole : Proper (q.view.flatten ++ xs))
    (ord : StartSorted xs) (past : ∀ j ∈ q.view.flatten, ∀ k ∈ xs, j.start ≤ k.start)
    (witness : ∃ t, q.count ≤ depth t q.view.flatten) :
    let final := (heapRun q xs).1
    OK final ∧ Good final.view ∧ final.view.flatten.Perm (q.view.flatten ++ xs) ∧
      ∃ t, final.count ≤ depth t final.view.flatten := by
  induction xs generalizing q with
  | nil =>
    simp only [heapRun,List.append_nil]
    exact ⟨ok,good,List.Perm.refl _,witness⟩
  | cons j xs ih =>
    let q' := (assign q j).1
    have H := assign_spec q j ok good (fun x hx => whole x (List.mem_append_left _ hx))
    obtain ⟨ok',good',eq,cnt⟩ := H
    change q'.view.flatten.Perm (j :: q.view.flatten) at eq
    have move : (q'.view.flatten ++ xs).Perm (q.view.flatten ++ j :: xs) :=
      (eq.append_right xs).trans List.perm_middle.symm
    have whole' : Proper (q'.view.flatten ++ xs) := fun x hx => whole x (move.mem_iff.mp hx)
    have past' : ∀ a ∈ q'.view.flatten, ∀ b ∈ xs, a.start ≤ b.start := by
      intro a ha b hb
      rcases List.mem_cons.mp (eq.mem_iff.mp ha) with rfl | ha
      · exact (List.pairwise_cons.mp ord).1 _ hb
      · exact past _ ha _ (List.mem_cons_of_mem _ hb)
    have witness' : ∃ t, q'.count ≤ depth t q'.view.flatten := by
      rcases cnt with len | ⟨len,blocked⟩
      · obtain ⟨t,wt⟩ := witness
        change q'.count = q.count at len
        refine ⟨t,?_⟩
        rw [depth_perm t eq,len]
        have mono := (List.sublist_cons_self j q.view.flatten).filter (busy t)
        exact wt.trans mono.length_le
      · change q'.count = q.count+1 at len
        refine ⟨j.start,?_⟩
        have lb := depth_lower j q.view good (fun x hx => past x hx j (by simp)) blocked
        have hit : busy j.start j = true :=
          decide_eq_true ⟨le_rfl,whole j (by simp)⟩
        rw [depth_perm _ eq,len]
        have lb' : q.count ≤ depth j.start q.view.flatten := by simpa only [view_length] using lb
        change q.count+1 ≤ ((j :: q.view.flatten).filter (busy j.start)).length
        rw [List.filter_cons_of_pos hit]
        exact Nat.succ_le_succ lb'
    obtain ⟨a,b,c,d⟩ := ih q' ok' good' whole' ord.tail past' witness'
    exact ⟨a,b,c.trans move,d⟩

def heapAllocate (xs : List Job) : Rooms × ℕ :=
  let r := heapRun emptyQueue xs
  (r.1.view,r.2)

theorem heap_allocate_optimal (xs : List Job) (p : Proper xs) (ord : StartSorted xs) :
    Good (heapAllocate xs).1 ∧ (heapAllocate xs).1.flatten.Perm xs ∧
      (∀ q : Rooms, Good q → q.flatten.Perm xs → (heapAllocate xs).1.length ≤ q.length) ∧
      (heapAllocate xs).2 ≤ xs.length * (2*Nat.log 2 xs.length+3) := by
  have emptyView : emptyQueue.view = [] := by simp [QueueState.view,QueueState.live,active,emptyQueue]
  obtain ⟨_,g,eq,⟨t,w⟩⟩ := heapRun_spec emptyQueue xs empty_ok (by simp [emptyView,Good])
    (by simpa [emptyView] using p) ord (by simp [emptyView]) ⟨0,Nat.zero_le _⟩
  have e : (heapAllocate xs).1.flatten.Perm xs := by simpa [heapAllocate,emptyView] using eq
  refine ⟨g,e,?_,heapRun_work _ _ _ (by simp [emptyQueue])⟩
  intro q h p
  have bound := depth_upper t q h
  have f : depth t (heapAllocate xs).1.flatten = depth t q.flatten :=
    depth_perm t (e.trans p.symm)
  have w' : (heapAllocate xs).1.length ≤ depth t (heapAllocate xs).1.flatten :=
    by simpa only [heapAllocate,view_length] using w
  exact (f ▸ w').trans bound

/-- Sort activities by starting time, then assign them with the min-heap. -/
def intervalPartition (xs : List Job) : Rooms × ℕ :=
  heapAllocate (xs.mergeSort (fun a b => decide (a.start ≤ b.start)))

theorem intervalPartition_spec (xs : List Job) (p : Proper xs) :
    Good (intervalPartition xs).1 ∧ (intervalPartition xs).1.flatten.Perm xs ∧
      (∀ r : Rooms, Good r → r.flatten.Perm xs → (intervalPartition xs).1.length ≤ r.length) ∧
      (intervalPartition xs).2 ≤ xs.length * (2*Nat.log 2 xs.length+3) := by
  let ys := xs.mergeSort (fun a b => decide (a.start ≤ b.start))
  have eq : ys.Perm xs := List.mergeSort_perm _ _
  have ord : StartSorted ys := by
    simpa [ys,StartSorted] using
      (List.sorted_mergeSort
        (le := fun (a b : Job) => decide (a.start ≤ b.start))
        (fun a b c e f => decide_eq_true ((of_decide_eq_true e).trans (of_decide_eq_true f)))
        (fun a b => by simpa using le_total a.start b.start) xs)
  obtain ⟨good,cover,opt,work⟩ := heap_allocate_optimal ys (fun j hj => p j (eq.mem_iff.mp hj)) ord
  exact ⟨good,cover.trans eq,fun r h perm => opt r h (perm.trans eq.symm),by
    simpa only [intervalPartition,← eq.length_eq] using work⟩

end CLRS.Greedy.Activity.Halls
