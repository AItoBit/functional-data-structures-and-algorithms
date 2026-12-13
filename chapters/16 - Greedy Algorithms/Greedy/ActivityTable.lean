import Greedy.Activity
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.Greedy.Activity

structure Item {m : ℕ} (bounds : Fin m → ℕ) where
  job : Job
  after : Fin m
  address : bounds after = job.finish

structure Cell where
  jobs : List Job
  value : ℤ
  deriving Repr

def empty : Cell := ⟨[],0⟩

def jobsOf {bounds : Fin m → ℕ} (xs : List (Item bounds)) := xs.map Item.job

def score (w : Job → ℤ) (xs : List Job) : ℤ := (xs.map w).sum

def Within (hi : ℕ) (xs : List Job) := ∀ j ∈ xs, j.finish ≤ hi

def Feasible (lo hi : ℕ) (xs ys : List Job) :=
  ys.Sublist xs ∧ Compatible ys ∧ Eligible lo ys ∧ Within hi ys

def Optimal (w : Job → ℤ) (lo hi : ℕ) (xs : List Job) (r : Cell) :=
  Feasible lo hi xs r.jobs ∧ score w r.jobs = r.value ∧
  ∀ ys, Feasible lo hi xs ys → score w ys ≤ r.value

def prepend (w : Job → ℤ) (x : Job) (r : Cell) : Cell :=
  ⟨x :: r.jobs,w x + r.value⟩

def better (x y : Cell) : Cell := if x.value ≤ y.value then y else x

theorem opt_empty (w : Job → ℤ) (lo hi : ℕ) : Optimal w lo hi [] empty := by
  refine ⟨⟨.slnil,.nil,by simp [Eligible,empty],by simp [Within,empty]⟩,rfl,?_⟩
  intro ys h
  have eq := List.sublist_nil.mp h.1
  subst ys
  simp [score,empty]

theorem skip_feasible (lo hi : ℕ) (x : Job) (xs ys : List Job) (h : Feasible lo hi xs ys) :
    Feasible lo hi (x :: xs) ys := ⟨h.1.cons x,h.2⟩

theorem take_feasible (lo hi : ℕ) (x : Job) (xs ys : List Job) (h : Feasible x.finish hi xs ys)
    (eligible : lo ≤ x.start) (inside : x.finish ≤ hi) (proper : x.start < x.finish) :
    Feasible lo hi (x :: xs) (x :: ys) := by
  refine ⟨h.1.cons₂ x,List.pairwise_cons.mpr ⟨h.2.2.1,h.2.1⟩,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact eligible
    · exact (eligible.trans proper.le).trans (h.2.2.1 j hj)
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun eq => eq ▸ inside) (h.2.2.2 j)

theorem tail_feasible (lo hi : ℕ) (x : Job) (xs ys : List Job)
    (sub : ys.Sublist xs) (h : Feasible lo hi (x :: xs) (x :: ys)) :
    Feasible x.finish hi xs ys :=
  ⟨sub,h.2.1.tail,(List.pairwise_cons.mp h.2.1).1,fun j hj => h.2.2.2 j (List.mem_cons_of_mem _ hj)⟩

theorem row_choice (w : Job → ℤ) (lo hi : ℕ) (x : Job) (xs : List Job) (skip take : Cell)
    (hx : x.start < x.finish) (hs : Optimal w lo hi xs skip)
    (ht : Optimal w x.finish hi xs take) :
    Optimal w lo hi (x :: xs)
      (if lo ≤ x.start ∧ x.finish ≤ hi then better skip (prepend w x take) else skip) := by
  by_cases e : lo ≤ x.start ∧ x.finish ≤ hi
  · rw [if_pos e]
    unfold better
    split
    · rename_i h
      refine ⟨take_feasible lo hi x xs _ ht.1 e.1 e.2 hx, ?_, ?_⟩
      · change w x + score w take.jobs = w x + take.value
        rw [ht.2.1]
      · intro ys hy
        cases sub : hy.1 with
        | cons _ s => exact (hs.2.2 _ ⟨s,hy.2⟩).trans h
        | cons₂ _ s =>
          have a := ht.2.2 _ (tail_feasible lo hi x xs _ s hy)
          change w x + score w _ ≤ w x + take.value
          omega
    · rename_i h
      refine ⟨skip_feasible lo hi x xs _ hs.1,hs.2.1,?_⟩
      intro ys hy
      cases sub : hy.1 with
      | cons _ s => exact hs.2.2 _ ⟨s,hy.2⟩
      | cons₂ _ s =>
        have a := ht.2.2 _ (tail_feasible lo hi x xs _ s hy)
        have upper : w x + take.value ≤ skip.value := le_of_lt (lt_of_not_ge h)
        change w x + score w _ ≤ skip.value
        omega
  · rw [if_neg e]
    refine ⟨skip_feasible lo hi x xs _ hs.1,hs.2.1,?_⟩
    intro ys hy
    cases sub : hy.1 with
    | cons _ s => exact hs.2.2 _ ⟨s,hy.2⟩
    | cons₂ _ s => exact (e ⟨hy.2.2.1 x (by simp),hy.2.2.2 x (by simp)⟩).elim

/-- Each row contains an entry for every possible preceding finish time.
The next row reads one old cell at the new job's finish just once. -/
def row {m : ℕ} (bounds : Fin m → ℕ) (w : Job → ℤ) (hi : ℕ) :
    List (Item bounds) → Vector Cell m
  | [] => Vector.replicate m empty
  | x :: xs =>
    let tail := row bounds w hi xs
    let take := prepend w x.job tail[x.after]
    Vector.ofFn fun i =>
      if bounds i ≤ x.job.start ∧ x.job.finish ≤ hi then better tail[i] take else tail[i]

theorem row_optimal {m : ℕ} (bounds : Fin m → ℕ) (w : Job → ℤ) (hi : ℕ)
    (xs : List (Item bounds)) (p : Proper (jobsOf xs)) (j : Fin m) :
    Optimal w (bounds j) hi (jobsOf xs) (row bounds w hi xs)[j] := by
  induction xs generalizing j with
  | nil => simpa [row,jobsOf] using opt_empty w (bounds j) hi
  | cons x xs ih =>
    have proper : Proper (jobsOf xs) := fun j hj => p j (List.mem_cons_of_mem _ hj)
    have h := ih proper j
    have q := ih proper x.after
    rw [x.address] at q
    simpa [row,jobsOf] using row_choice w (bounds j) hi x.job (jobsOf xs)
      (row bounds w hi xs)[j] (row bounds w hi xs)[x.after] (p _ (by simp [jobsOf])) h q

def bounds (xs : List Job) (i : Fin (xs.length+1)) : ℕ :=
  if i.val = 0 then 0 else (xs[i.val-1]?.getD ⟨0,0⟩).finish

def indexed (xs : List Job) : List (Item (bounds xs)) :=
  List.ofFn fun i : Fin xs.length =>
    ⟨xs[i], i.succ, by simp [bounds]⟩

theorem indexed_jobs (xs : List Job) : jobsOf (indexed xs) = xs := by
  simp only [indexed,jobsOf,List.map_ofFn,Function.comp_apply]
  exact xs.ofFn_getElem

def weighted (w : Job → ℤ) (xs : List Job) (hi : ℕ) : Cell :=
  (row (bounds xs) w hi (indexed xs))[0]

theorem weighted_spec (w : Job → ℤ) (xs : List Job) (hi : ℕ) (h : Proper xs) :
    Optimal w 0 hi xs (weighted w xs hi) := by
  have proof := row_optimal (bounds xs) w hi (indexed xs) (by rwa [indexed_jobs]) 0
  simpa [bounds,indexed_jobs,weighted] using proof

/-- All lower/upper boundary subproblems for the count objective. The displayed
row uses the upper boundary's start and the lower boundary's finish. -/
def intervalTable (xs : List Job) (upperStarts : List ℕ) :
    List (Vector Cell (xs.length+1)) :=
  upperStarts.map (fun hi => row (bounds xs) (fun _ => 1) hi (indexed xs))

theorem interval_cell (xs : List Job) (upperStarts : List ℕ) (hi : Fin upperStarts.length)
    (lo : Fin (xs.length+1)) (h : Proper xs) :
    Optimal (fun _ => 1) (bounds xs lo) upperStarts[hi] xs
      ((intervalTable xs upperStarts)[hi]'(by simp [intervalTable]))[lo] := by
  have proof := row_optimal (bounds xs) (fun _ => 1) upperStarts[hi] (indexed xs)
    (by rwa [indexed_jobs]) lo
  simpa [intervalTable,indexed_jobs] using proof

theorem row_work (n m : ℕ) : (List.replicate n m).sum = n*m := by simp

theorem interval_work (n : ℕ) : (List.replicate (n+1) (n*(n+1))).sum = n*(n+1)*(n+1) := by
  simp [Nat.mul_comm, Nat.mul_assoc]

end CLRS.Greedy.Activity
