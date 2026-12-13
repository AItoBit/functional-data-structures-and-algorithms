import Greedy.Activity

namespace CLRS.Greedy.Activity.Halls

abbrev Rooms := List (List Job)

/-- Each room records its last activity first. -/
def Good (r : Rooms) := ∀ xs ∈ r, xs ≠ [] ∧ xs.Pairwise (fun a b => Before b a)

def canUse (j : Job) : List Job → Bool
  | [] => true
  | x :: _ => decide (x.finish ≤ j.start)

/-- Reuse an available room, creating a new room precisely when none is free.
This executable version scans rooms rather than using a minimum queue. -/
def place (j : Job) : Rooms → Rooms
  | [] => [[j]]
  | xs :: rooms => if canUse j xs then (j :: xs) :: rooms else xs :: place j rooms

def run (r : Rooms) : List Job → Rooms
  | [] => r
  | j :: jobs => run (place j r) jobs

def busy (t : ℕ) (j : Job) : Bool := decide (j.start ≤ t ∧ t < j.finish)

def depth (t : ℕ) (xs : List Job) : ℕ := (xs.filter (busy t)).length

def StartSorted (xs : List Job) := xs.Pairwise (fun a b => a.start ≤ b.start)

theorem one_room (t : ℕ) (xs : List Job) (h : xs.Pairwise (fun a b => Before b a)) :
    depth t xs ≤ 1 := by
  induction xs with
  | nil => simp [depth]
  | cons x xs ih =>
    have inner := ih h.tail
    by_cases hit : busy t x = true
    · have hbusy : x.start ≤ t ∧ t < x.finish := of_decide_eq_true hit
      have off : ∀ j ∈ xs, busy t j = false := by
        intro j hj
        have hle : j.finish ≤ x.start := (List.pairwise_cons.mp h).1 j hj
        simp [busy, show ¬ (j.start ≤ t ∧ t < j.finish) from fun e => by omega]
      have empty : xs.filter (busy t) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        have mem := List.mem_filter.mp hj
        simp [off j mem.1] at mem
      simp [depth,hit,empty]
    · simpa [depth,hit] using inner

theorem depth_upper (t : ℕ) (r : Rooms) (h : Good r) :
    depth t r.flatten ≤ r.length := by
  induction r with
  | nil => simp [depth]
  | cons xs rs ih =>
    have a := one_room t xs (h xs (by simp)).2
    have b := ih (fun ys hy => h ys (List.mem_cons_of_mem _ hy))
    simp [depth, List.filter_append] at *
    omega

theorem place_perm (j : Job) (r : Rooms) : (place j r).flatten.Perm (j :: r.flatten) := by
  induction r with
  | nil => simp [place]
  | cons xs rs ih =>
    by_cases h : canUse j xs = true
    · simp [place,h]
    · simp only [place,if_neg h,List.flatten_cons]
      exact (ih.append_left xs).trans List.perm_middle

theorem place_good (j : Job) (r : Rooms) (g : Good r) (hp : Proper r.flatten) :
    Good (place j r) := by
  induction r with
  | nil =>
    intro xs hm
    have e : xs = [j] := by simpa [place] using hm
    subst xs
    simp
  | cons xs rs ih =>
    have head := g xs (by simp)
    have tail : Good rs := fun ys hy => g ys (List.mem_cons_of_mem _ hy)
    by_cases h : canUse j xs = true
    · simp only [place, if_pos h]
      intro ys hy
      rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨List.cons_ne_nil _ _, List.pairwise_cons.mpr ⟨?_,head.2⟩⟩
        intro y hy
        cases xs with
        | nil => simp at hy
        | cons a as =>
          have e : a.finish ≤ j.start := of_decide_eq_true h
          rcases List.mem_cons.mp hy with rfl | hy
          · exact e
          · have f : y.finish ≤ a.start := (List.pairwise_cons.mp head.2).1 y hy
            have p := hp a (by simp)
            exact f.trans (p.le.trans e)
      · exact tail _ hy
    · simp only [place, if_neg h]
      intro ys hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact head
      · exact ih tail (fun x hx => hp x (by simp [hx])) ys hy

theorem place_count (j : Job) (r : Rooms) :
    (place j r).length = r.length ∨
      ((place j r).length = r.length + 1 ∧ ∀ xs ∈ r, canUse j xs = false) := by
  induction r with
  | nil => simp [place]
  | cons xs rs ih =>
    by_cases can : canUse j xs = true
    · simp [place,can]
    · have no : canUse j xs = false := Bool.eq_false_iff.mpr can
      rcases ih with len | ⟨len,all⟩
      · left; simp [place,no,len]
      · right
        refine ⟨by simp [place,no,len], ?_⟩
        intro ys hy
        exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ no) (all ys)

theorem depth_lower (j : Job) (r : Rooms) (g : Good r)
    (past : ∀ a ∈ r.flatten, a.start ≤ j.start) (blocked : ∀ xs ∈ r, canUse j xs = false) :
    r.length ≤ depth j.start r.flatten := by
  induction r with
  | nil => simp [depth]
  | cons xs rs ih =>
    have wr := blocked xs (by simp)
    have d := ih (fun ys hy => g ys (List.mem_cons_of_mem _ hy))
      (fun a ha => past a (by simp [ha]))
      (fun ys hy => blocked ys (List.mem_cons_of_mem _ hy))
    cases xs with
    | nil => simp [canUse] at wr
    | cons a as =>
      have started := past a (by simp)
      have late : j.start < a.finish := by simpa [canUse] using wr
      have hit : busy j.start a = true := decide_eq_true ⟨started,late⟩
      simp [depth, List.filter_append,hit] at *
      omega

theorem depth_perm (t : ℕ) {xs ys : List Job} (p : xs.Perm ys) : depth t xs = depth t ys :=
  (p.filter _).length_eq

theorem run_spec (r : Rooms) (xs : List Job) (good : Good r) (whole : Proper (r.flatten ++ xs))
    (ord : StartSorted xs) (past : ∀ j ∈ r.flatten, ∀ k ∈ xs, j.start ≤ k.start)
    (witness : ∃ t, r.length ≤ depth t r.flatten) :
    Good (run r xs) ∧ (run r xs).flatten.Perm (r.flatten ++ xs) ∧
      ∃ t, (run r xs).length ≤ depth t (run r xs).flatten := by
  induction xs generalizing r with
  | nil => simpa [run] using And.intro good (And.intro (List.Perm.refl r.flatten) witness)
  | cons j xs ih =>
    let r' := place j r
    have eq : r'.flatten.Perm (j :: r.flatten) := place_perm j r
    have good' : Good r' := place_good j r good (fun x hx => whole x (List.mem_append_left _ hx))
    have move : (r'.flatten ++ xs).Perm (r.flatten ++ j :: xs) :=
      (eq.append_right xs).trans List.perm_middle.symm
    have whole' : Proper (r'.flatten ++ xs) := fun x hx => whole x (move.mem_iff.mp hx)
    have past' : ∀ a ∈ r'.flatten, ∀ b ∈ xs, a.start ≤ b.start := by
      intro a ha b hb
      rcases List.mem_cons.mp (eq.mem_iff.mp ha) with rfl | ha
      · exact (List.pairwise_cons.mp ord).1 _ hb
      · exact past _ ha _ (List.mem_cons_of_mem _ hb)
    have witness' : ∃ t, r'.length ≤ depth t r'.flatten := by
      rcases place_count j r with len | ⟨len,blocked⟩
      · obtain ⟨t,wt⟩ := witness
        refine ⟨t,?_⟩
        rw [depth_perm t eq,len]
        have mono := (List.sublist_cons_self j r.flatten).filter (busy t)
        exact wt.trans mono.length_le
      · refine ⟨j.start,?_⟩
        have lb := depth_lower j r good (fun x hx => past x hx j (by simp)) blocked
        have hit : busy j.start j = true :=
          decide_eq_true ⟨le_rfl,whole j (by simp)⟩
        rw [depth_perm _ eq,len]
        simpa [depth,hit] using Nat.succ_le_succ lb
    obtain ⟨a,b,c⟩ := ih r' good' whole' ord.tail past' witness'
    exact ⟨a,b.trans move,c⟩

def allocate (xs : List Job) := run [] xs

theorem allocate_optimal (xs : List Job) (p : Proper xs) (ord : StartSorted xs) :
    Good (allocate xs) ∧ (allocate xs).flatten.Perm xs ∧
    ∀ q : Rooms, Good q → q.flatten.Perm xs → (allocate xs).length ≤ q.length := by
  obtain ⟨g,eq,⟨t,w⟩⟩ := run_spec [] xs (by simp [Good]) (by simpa using p) ord (by simp)
    ⟨0,Nat.zero_le _⟩
  have e : (allocate xs).flatten.Perm xs := by simpa [allocate] using eq
  refine ⟨g,e,?_⟩
  intro q h p
  have bound := depth_upper t q h
  have f : depth t (allocate xs).flatten = depth t q.flatten :=
    depth_perm t (e.trans p.symm)
  change (allocate xs).length ≤ depth t (allocate xs).flatten at w
  rw [f] at w
  exact w.trans bound

end CLRS.Greedy.Activity.Halls
