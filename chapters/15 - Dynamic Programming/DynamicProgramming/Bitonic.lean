import Mathlib.Algebra.Order.Monoid.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CLRS.DynamicProgramming.Bitonic

inductive Plan where
  | start
  | extend (previous : Plan)
  | turn (previous : Plan)
  deriving Repr

/-- Two increasing paths from zero cover a prefix of the point order.
The right path ends at the newest point. A turn extends the other path
and swaps the names of the two paths. -/
inductive Trace [Add W] (d : ℕ → ℕ → W) : ℕ → ℕ → Plan → W → Prop where
  | start : Trace d 0 1 .start (d 0 1)
  | extend : Trace d i j p v → Trace d i (j+1) (.extend p) (v+d j (j+1))
  | turn : Trace d i j p v → Trace d j (j+1) (.turn p) (v+d i (j+1))

theorem Trace.ordered [Add W] {d : ℕ → ℕ → W} {i j : ℕ} {p v} (h : Trace d i j p v) :
    i < j := by
  induction h with
  | start => decide
  | extend _ ih => omega
  | turn _ _ => omega

structure Candidate (W : Type*) where
  left : ℕ
  plan : Plan
  score : W

def start (d : ℕ → ℕ → W) : Candidate W := ⟨0,.start,d 0 1⟩

def stretch [Add W] (d : ℕ → ℕ → W) (j : ℕ) (u : Candidate W) : Candidate W :=
  ⟨u.left,.extend u.plan,u.score + d j (j+1)⟩

def turnAt [Add W] (d : ℕ → ℕ → W) (j : ℕ) (u : Candidate W) : Candidate W :=
  ⟨j,.turn u.plan,u.score + d u.left (j+1)⟩

def close [Add W] (d : ℕ → ℕ → W) (j : ℕ) (u : Candidate W) : Candidate W :=
  ⟨u.left,u.plan,u.score + d u.left j⟩

def winner [LE W] [DecidableLE W] : List (Candidate W) → Option (Candidate W)
  | [] => none
  | x :: xs =>
    match winner xs with
    | none => some x
    | some y => some (if x.score ≤ y.score then x else y)

variable [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

omit [AddCommMonoid W] [IsOrderedAddMonoid W] in
theorem winner_exists (xs : List (Candidate W)) (hn : xs ≠ []) :
    ∃ c, winner xs = some c ∧ c ∈ xs ∧ ∀ x ∈ xs, c.score ≤ x.score := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,rfl,by simp,by simp⟩
    | cons a xs =>
      obtain ⟨c,hc,hm,hl⟩ := ih (by simp)
      rw [winner,hc]
      by_cases h : x.score ≤ c.score
      · refine ⟨x,by simp [h],by simp,?_⟩
        intro z hz
        exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ le_rfl) (fun hz => h.trans (hl _ hz))
      · refine ⟨c,by simp [h],List.mem_cons_of_mem _ hm,?_⟩
        intro z hz
        exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ le_of_not_ge h) (hl z)

def Best (d : ℕ → ℕ → W) (j : ℕ) (c : Candidate W) :=
  Trace d c.left j c.plan c.score ∧ ∀ p v, Trace d c.left j p v → c.score ≤ v

def Complete (d : ℕ → ℕ → W) (j : ℕ) (xs : List (Candidate W)) :=
  (∀ c ∈ xs, Best d j c) ∧ ∀ i < j, ∃ c ∈ xs, c.left = i

def step (d : ℕ → ℕ → W) (j : ℕ) (xs : List (Candidate W)) : List (Candidate W) :=
  xs.map (stretch d j) ++ (winner (xs.map (turnAt d j))).toList

def front (d : ℕ → ℕ → W) : ℕ → List (Candidate W)
  | 0 => [start d]
  | m+1 => step d (m+1) (front d m)

theorem stretch_best (d : ℕ → ℕ → W) (j : ℕ) (c : Candidate W)
    (h : Best d j c) (hj : 0 < j) : Best d (j+1) (stretch d j c) := by
  cases c with
  | mk i plan value =>
    refine ⟨.extend h.1, ?_⟩
    intro p v hv
    change Trace d i (j+1) p v at hv
    have ci := h.1.ordered
    cases hv with
    | start => omega
    | extend hv => exact add_le_add_right (h.2 _ _ hv) _
    | turn hv => exact (Nat.lt_irrefl _ ci).elim

theorem step_complete (d : ℕ → ℕ → W) (j : ℕ) (xs : List (Candidate W))
    (h : Complete d j xs) (hj : 0 < j) : Complete d (j+1) (step d j xs) := by
  obtain ⟨initial,hi,_⟩ := h.2 0 hj
  have ne : xs.map (turnAt d j) ≠ [] := fun eq => by
    have hm : turnAt d j initial ∈ xs.map (turnAt d j) := List.mem_map.mpr ⟨initial,hi,rfl⟩
    rw [eq] at hm
    exact List.not_mem_nil hm
  obtain ⟨y,ey,hy,least⟩ := winner_exists _ ne
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hy
  subst y
  have near : Best d (j+1) (turnAt d j z) := by
    refine ⟨.turn (h.1 z hz).1, ?_⟩
    intro p v hv
    change Trace d j (j+1) p v at hv
    cases hv with
    | start => omega
    | extend hp => exact (Nat.lt_irrefl _ hp.ordered).elim
    | @turn i _ p' v' hp =>
      obtain ⟨w,hw,eqw⟩ := h.2 i hp.ordered
      have u := h.1 w hw
      rw [← eqw] at hp
      have bound := least _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
      exact bound.trans (by simpa [turnAt,eqw] using add_le_add_right (u.2 _ _ hp) (d i (j+1)))
  rw [step, ey]
  refine ⟨?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hm | hm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact stretch_best d j _ (h.1 v hv) hj
    · have eq : c = turnAt d j z := by simpa using hm
      exact eq.symm ▸ near
  · intro i hi
    by_cases e : i = j
    · subst i
      exact ⟨turnAt d j z,List.mem_append_right _ (by simp),rfl⟩
    · obtain ⟨v,hv,eq⟩ := h.2 i (by omega)
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩),eq⟩

theorem front_complete (d : ℕ → ℕ → W) (m : ℕ) : Complete d (m+1) (front d m) := by
  induction m with
  | zero =>
    refine ⟨?_,?_⟩
    · intro c hc
      have eq : c = start d := by simpa [front] using hc
      subst c
      refine ⟨.start,?_⟩
      intro p v h
      change Trace d 0 1 p v at h
      cases h with
      | start => exact le_rfl
      | extend h => exact (Nat.lt_irrefl _ h.ordered).elim
      | turn h => exact (Nat.not_lt_zero _ h.ordered).elim
    · intro i hi
      have : i = 0 := by omega
      exact ⟨start d,by simp [front],this.symm⟩
  | succ m ih => exact step_complete d (m+1) (front d m) ih (by omega)

def solve (d : ℕ → ℕ → W) (m : ℕ) : Option (Candidate W) :=
  winner ((front d m).map (close d (m+1)))

theorem solve_spec (d : ℕ → ℕ → W) (m : ℕ) :
    ∃ c opt, solve d m = some c ∧ Trace d c.left (m+1) c.plan opt ∧
      c.score = opt + d c.left (m+1) ∧
      ∀ i p v, Trace d i (m+1) p v → c.score ≤ v + d i (m+1) := by
  have ht := front_complete d m
  obtain ⟨u,hu,_⟩ := ht.2 0 (by omega)
  have ne : (front d m).map (close d (m+1)) ≠ [] := fun eq => by
    have hv : close d (m+1) u ∈ (front d m).map (close d (m+1)) :=
      List.mem_map.mpr ⟨u,hu,rfl⟩
    rw [eq] at hv
    exact List.not_mem_nil hv
  obtain ⟨c,hc,mem,least⟩ := winner_exists _ ne
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  refine ⟨_, z.score, hc, (ht.1 z hz).1, rfl, ?_⟩
  intro i p v h
  obtain ⟨a,ha,eq⟩ := ht.2 i h.ordered
  have h' := (ht.1 a ha).2 p v (eq.symm ▸ h)
  exact (least _ (List.mem_map.mpr ⟨a,ha,rfl⟩)).trans
    (by simpa [close,eq] using add_le_add_right h' (d i (m+1)))

theorem front_length (d : ℕ → ℕ → W) (m : ℕ) :
    (front d m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨u,hu,_⟩ := (front_complete d m).2 0 (by omega)
    have ne : (front d m).map (turnAt d (m+1)) ≠ [] := fun eq => by
      have hm : turnAt d (m+1) u ∈ (front d m).map (turnAt d (m+1)) :=
        List.mem_map.mpr ⟨u,hu,rfl⟩
      rw [eq] at hm
      exact List.not_mem_nil hm
    obtain ⟨z,hz,_,_⟩ := winner_exists _ ne
    simp [front, step, hz, ih]

/-- Three scans form a column and two scans choose the closing edge.
Candidates refer to previous plans without copying them. -/
def columnWork (d : ℕ → ℕ → W) : ℕ → ℕ
  | 0 => 1
  | m+1 => columnWork d m + 3*(front d m).length

theorem solve_work (d : ℕ → ℕ → W) (m : ℕ) :
    columnWork d m + 2*(front d m).length ≤ 2*(m+2)^2 := by
  have h : 2*columnWork d m = 3*m*(m+1)+2 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [columnWork, front_length]; nlinarith
  rw [front_length]
  nlinarith

/-- Recover both paths in reverse order using one constant-time cons per step. -/
def arms : Plan → List ℕ × List ℕ
  | .start => ([0],[1,0])
  | .extend p => let (l,r) := arms p; (l,(r.headD 0 + 1)::r)
  | .turn p => let (l,r) := arms p; (r,(r.headD 0 + 1)::l)

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem arm_ends {d : ℕ → ℕ → W} {i j : ℕ} {p v} (h : Trace d i j p v) :
    (arms p).1.headD 0 = i ∧ (arms p).2.headD 0 = j := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | extend h ih => exact ⟨ih.1,by simp [arms, ← List.headD_eq_head?_getD, ih.2]⟩
  | turn h ih => exact ⟨ih.2,by simp [arms, ← List.headD_eq_head?_getD, ih.2]⟩

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem arms_cover {d : ℕ → ℕ → W} {i j : ℕ} {p v} (h : Trace d i j p v) :
    ((arms p).1 ++ (arms p).2).Perm (0 :: List.range (j+1)) := by
  induction h with
  | start => decide
  | @extend i j p v h ih =>
    have e := (arm_ends h).2
    rw [arms]
    dsimp only
    rw [e, List.range_succ, ← List.cons_append]
    have move : ((j+1) :: 0 :: List.range (j+1)).Perm ((0 :: List.range (j+1)) ++ [j+1]) :=
      by simpa using (List.perm_middle (a:=j+1) (l₁:=0 :: List.range (j+1)) (l₂:=[])).symm
    exact List.perm_middle.trans ((List.Perm.cons _ ih).trans move)
  | @turn i j p v h ih =>
    have e := (arm_ends h).2
    rw [arms]
    dsimp only
    rw [e, List.range_succ, ← List.cons_append]
    have move : ((j+1) :: 0 :: List.range (j+1)).Perm ((0 :: List.range (j+1)) ++ [j+1]) :=
      by simpa using (List.perm_middle (a:=j+1) (l₁:=0 :: List.range (j+1)) (l₂:=[])).symm
    exact List.perm_middle.trans ((List.Perm.cons _ ((List.perm_append_comm).trans ih)).trans move)

end CLRS.DynamicProgramming.Bitonic
