import Greedy.Activity

namespace CLRS.Greedy.Activity

def Bounded (m : ℕ) (xs : List Job) := ∀ j ∈ xs, j.start ≤ m ∧ j.finish ≤ m

def reflect (m : ℕ) (x : Job) : Job := ⟨m-x.finish,m-x.start⟩

def flip (m : ℕ) (xs : List Job) := xs.reverse.map (reflect m)

theorem reflect_twice (m : ℕ) (x : Job) (h₁ : x.start ≤ m) (h₂ : x.finish ≤ m) :
    reflect m (reflect m x) = x := by
  cases x
  simp only [reflect, Job.mk.injEq] at *
  omega

theorem flip_involutive (m : ℕ) (xs : List Job) (h : Bounded m xs) : flip m (flip m xs) = xs := by
  rw [flip, flip, ← List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  refine List.map_congr_left ?_
  intro x hx
  exact reflect_twice m x (h x hx).1 (h x hx).2

theorem flip_sub {xs ys : List Job} (m : ℕ) (h : xs.Sublist ys) : (flip m xs).Sublist (flip m ys) :=
  h.reverse.map _

theorem flip_bound (m : ℕ) (xs : List Job) : Bounded m (flip m xs) := by
  intro j hj
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨Nat.sub_le .., Nat.sub_le ..⟩

theorem flip_proper (m : ℕ) (xs : List Job) (hp : Proper xs) (hb : Bounded m xs) :
    Proper (flip m xs) := by
  intro j hj
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
  have p := hp x (List.mem_reverse.mp hx)
  have q := (hb x (List.mem_reverse.mp hx)).2
  simp only [reflect]
  omega

theorem flip_start_sorted (m : ℕ) (xs : List Job)
    (hs : xs.Pairwise (fun a b => a.start ≤ b.start)) :
    FinishSorted (flip m xs) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  exact hs.imp (fun h => Nat.sub_le_sub_left h m)

theorem flip_compatible (m : ℕ) (xs : List Job) (h : Compatible xs) :
    Compatible (flip m xs) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  exact h.imp (fun e => Nat.sub_le_sub_left e m)

def latest (m : ℕ) (xs : List Job) := flip m (select 0 (flip m xs))

theorem latest_spec (m : ℕ) (xs : List Job) (hp : Proper xs) (hb : Bounded m xs)
    (hs : xs.Pairwise (fun a b => a.start ≤ b.start)) :
    (latest m xs).Sublist xs ∧ Compatible (latest m xs) ∧
      ∀ ys, ys.Sublist xs → Compatible ys → ys.length ≤ (latest m xs).length := by
  obtain ⟨h, c, _⟩ := select_spec 0 (flip m xs) (flip_proper m xs hp hb)
  refine ⟨?_,flip_compatible m _ c, ?_⟩
  · have s := flip_sub m h
    rwa [flip_involutive m xs hb] at s
  · intro ys hy cy
    have e := opt 0 (flip m xs) (flip m ys) (flip_start_sorted m xs hs) (flip_sub m hy)
      (flip_compatible m ys cy) (fun _ _ => Nat.zero_le _)
    simpa [latest, flip] using e

instance (a b : Job) : Decidable (Before a b) :=
  inferInstanceAs (Decidable (a.finish ≤ b.start))

instance (xs : List Job) : Decidable (Compatible xs) :=
  inferInstanceAs (Decidable (xs.Pairwise Before))

instance (xs : List Job) : Decidable (FinishSorted xs) :=
  by unfold FinishSorted; infer_instance

def nonoverlap (a b : Job) : Bool := decide (Before a b ∨ Before b a)

def remaining (a : Job) (xs : List Job) := xs.filter (nonoverlap a)

def conflicts (a : Job) (xs : List Job) := (xs.filter (fun b => ! nonoverlap a b)).length

def duration (a : Job) := a.finish - a.start

theorem forced_first_bound (a : Job) (xs ys : List Job)
    (hs : FinishSorted (remaining a xs)) (sub : ys.Sublist (remaining a xs))
    (ok : Compatible ys) : 1 + ys.length ≤ 1 + (select 0 (remaining a xs)).length :=
  Nat.add_le_add_left (opt 0 _ ys hs sub ok (fun _ _ => Nat.zero_le _)) 1

def shortBad : Job := ⟨2,4⟩
def shortOthers : List Job := [⟨0,3⟩,⟨3,6⟩]

theorem shortest_duration_failure :
    (shortOthers.all (fun x => decide (duration shortBad < duration x))) = true ∧
      remaining shortBad shortOthers = [] ∧ Compatible shortOthers := by decide

def earlyBad : Job := ⟨0,8⟩
def earlyOthers : List Job := [⟨1,3⟩,⟨3,5⟩]

theorem earliest_start_failure :
    (earlyOthers.all (fun x => decide (earlyBad.start < x.start))) = true ∧
      remaining earlyBad earlyOthers = [] ∧ Compatible earlyOthers := by decide

def conflictBad : Job := ⟨4,8⟩
def conflictOthers : List Job :=
  [⟨0,2⟩,⟨0,3⟩,⟨0,4⟩,⟨1,4⟩,⟨2,6⟩,⟨6,10⟩,⟨8,11⟩,⟨8,12⟩,⟨9,12⟩,⟨10,12⟩]

theorem fewest_conflicts_failure :
    (conflictOthers.all (fun x => decide (conflicts conflictBad (conflictBad :: conflictOthers) < conflicts x (conflictBad :: conflictOthers)))) = true ∧
    FinishSorted (remaining conflictBad conflictOthers) ∧
    (select 0 (remaining conflictBad conflictOthers)).length = 2 ∧
    (∃ ys : List Job, ys.Sublist conflictOthers ∧ Compatible ys ∧ ys.length = 4) := by
  refine ⟨by decide,by decide,by decide, [⟨0,2⟩,⟨2,6⟩,⟨6,10⟩,⟨10,12⟩],by decide,by decide,rfl⟩

end CLRS.Greedy.Activity
