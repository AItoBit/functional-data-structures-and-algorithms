import ComputationalGeometry.Core
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CLRS.ComputationalGeometry.Graham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- View the current stack from its top. The pivot stays in the output
outside the stack of strict polar rays. -/
def push (c : Point K) : List (Point K) → List (Point K)
  | b::a::rest => if 0 < orient a b c then c::b::a::rest else push c (a::rest)
  | rest => c::rest

def scanFrom (stack : List (Point K)) (rays : List (Point K)) : List (Point K) :=
  rays.foldl (fun s r => push r s) stack

def scanSorted (p : Point K) (rays : List (Point K)) : List (Point K) :=
  p :: (scanFrom [] rays).reverse

def pointSet (l : List (Point K)) : Set (Point K) := {x | x ∈ l}

def hull (l : List (Point K)) : Set (Point K) := convexHull K (pointSet l)

theorem hull_mem_of_mem {v : Point K} {l : List (Point K)} (h : v ∈ l) : v ∈ hull l :=
  subset_convexHull K (s := pointSet l) h

theorem hull_min {l : List (Point K)} {s : Set (Point K)} (hs : Convex K s)
    (h : ∀ x ∈ l, x ∈ s) : hull l ⊆ s :=
  convexHull_min h hs

theorem convex_hull (l : List (Point K)) : Convex K (hull l) := convex_convexHull K _

theorem point_in_triangle {s : Set (Point K)} (conv : Convex K s)
    {p a b c : Point K} (hp : p ∈ s) (ha : a ∈ s) (hc : c ∈ s)
    (hpa : 0 ≤ orient p a b) (hpc : 0 ≤ orient p b c)
    (hac : 0 < orient p a c) (turn : orient a b c ≤ 0) : b ∈ s := by
  let d := orient p a c
  let u := orient p b c / d
  let v := orient p a b / d
  have du : 0 ≤ u := div_nonneg hpc hac.le
  have dv : 0 ≤ v := div_nonneg hpa hac.le
  have id : orient p a b + orient p b c - orient p a c = orient a b c := by unfold orient; ring
  have uv : u+v ≤ 1 := by
    change orient p b c / d + orient p a b / d ≤ 1
    rw [← add_div,div_le_iff₀ hac,one_mul]
    linarith
  let w : Fin 3 → K := ![1-u-v,u,v]
  let z : Fin 3 → Point K := ![p,a,c]
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i <;> simp [w, du, dv]
    linarith
  have hz (i : Fin 3) : z i ∈ s := by fin_cases i <;> simp [z, hp, ha, hc]
  have sum : (∑ i : Fin 3, w i) = 1 := by simp [Fin.sum_univ_succ,w]
  have result := conv.sum_mem (fun i _ => hw i) sum (fun i _ => hz i)
  have coordinates : (∑ i : Fin 3, w i • z i) = b := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, w, z,
      add_zero]
    apply Prod.ext
    all_goals
      change ((1-u-v)*_ + (u*_ + v*_)) = _
      dsimp [u,v,d]
      field_simp [hac.ne']
      unfold orient
      ring
  rwa [coordinates] at result

/-- For a stack seen from the top, point order is reversed. -/
def RayStack (p : Point K) (stack : List (Point K)) :=
  stack.Pairwise fun b a => 0 < orient p a b

def After (p c : Point K) (stack : List (Point K)) :=
  ∀ a ∈ stack, 0 < orient p a c

theorem push_subset (c : Point K) (stack : List (Point K)) :
    ∀ x ∈ push c stack, x ∈ c::stack := by
  induction stack with
  | nil => simp [push]
  | cons b tail ih =>
    cases tail with
    | nil => simp [push]
    | cons a rest =>
      rw [push]
      split
      · exact fun _ h => h
      · intro x hx
        have h := ih x hx
        simp only [List.mem_cons] at h ⊢
        tauto

theorem push_contains (c : Point K) (stack : List (Point K)) :
    c ∈ push c stack := by
  induction stack with
  | nil => simp [push]
  | cons b tail ih =>
    cases tail with
    | nil => simp [push]
    | cons a rest =>
      rw [push]
      split
      · simp
      · exact ih

theorem push_hull (p c : Point K) (stack : List (Point K)) (ordered : RayStack p stack)
    (incoming : After p c stack) : hull (p :: push c stack) = hull (p :: c :: stack) := by
  induction stack with
  | nil => rfl
  | cons b tail ih =>
    cases tail with
    | nil => rfl
    | cons a rest =>
      rw [push]
      split
      · rfl
      · rename_i h
        have localOrder := (List.pairwise_cons.mp ordered).1 a (by simp)
        have tailOrder := (List.pairwise_cons.mp ordered).2
        have ha := incoming a (by simp)
        have hb := incoming b (by simp)
        have eq := ih tailOrder (fun x hx => incoming x (List.mem_cons_of_mem _ hx))
        rw [eq]
        apply Set.Subset.antisymm
        · apply hull_min (convex_hull _)
          intro x hx
          apply hull_mem_of_mem
          simp only [List.mem_cons] at hx ⊢
          tauto
        · apply hull_min (convex_hull _)
          intro x hx
          have drop : b ∈ hull (p::c::a::rest) :=
            point_in_triangle (convex_hull _) (hull_mem_of_mem (by simp))
              (hull_mem_of_mem (by simp)) (hull_mem_of_mem (by simp))
              localOrder.le hb.le ha (le_of_not_gt h)
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hm
          · exact hull_mem_of_mem (by simp)
          · exact hull_mem_of_mem (by simp)
          · exact drop
          · exact hull_mem_of_mem (by simp)
          · exact hull_mem_of_mem (by simp [hm])

theorem hull_congr {a b : List (Point K)} (h : ∀ x, x ∈ a ↔ x ∈ b) : hull a = hull b := by
  apply congrArg (convexHull K)
  ext x
  exact h x

theorem hull_append_congr {a b c : List (Point K)} (h : hull a = hull b) :
    hull (a++c) = hull (b++c) := by
  apply Set.Subset.antisymm
  · apply hull_min (convex_hull _)
    intro x hx
    rcases List.mem_append.mp hx with ha | hc
    · have hxb : x ∈ hull b := h ▸ hull_mem_of_mem ha
      exact hull_min (convex_hull _) (fun y hy => hull_mem_of_mem (List.mem_append_left c hy)) hxb
    · exact hull_mem_of_mem (List.mem_append_right b hc)
  · apply hull_min (convex_hull _)
    intro x hx
    rcases List.mem_append.mp hx with hb | hc
    · have hxa : x ∈ hull a := h.symm ▸ hull_mem_of_mem hb
      exact hull_min (convex_hull _) (fun y hy => hull_mem_of_mem (List.mem_append_left c hy)) hxa
    · exact hull_mem_of_mem (List.mem_append_right a hc)

theorem push_rayStack (p c : Point K) (stack : List (Point K)) (order : RayStack p stack)
    (after : After p c stack) : RayStack p (push c stack) := by
  induction stack with
  | nil => simp [push,RayStack]
  | cons b tail ih =>
    cases tail with
    | nil =>
      apply List.pairwise_cons.mpr
      exact ⟨after,order⟩
    | cons a rest =>
      rw [push]
      split
      · exact List.pairwise_cons.mpr ⟨after,order⟩
      · exact ih (List.pairwise_cons.mp order).2
          (fun x hx => after x (List.mem_cons_of_mem _ hx))

/-- The scan preserves the geometric convex hull of all processed rays. -/
theorem scanFrom_hull (p : Point K) (stack rays : List (Point K))
    (order : RayStack p stack) (raysOrder : rays.Pairwise (fun a b => 0 < orient p a b))
    (after : ∀ c ∈ rays, After p c stack) :
    hull (p :: scanFrom stack rays) = hull (p :: stack++rays) := by
  induction rays generalizing stack with
  | nil => simp [scanFrom]
  | cons c rest ih =>
    have hc := after c (by simp)
    have new := push_rayStack p c stack order hc
    have later (x : Point K) (hx : x ∈ rest) : After p x (push c stack) := by
      intro a ha
      rcases List.mem_cons.mp (push_subset c stack a ha) with rfl | ha
      · exact (List.pairwise_cons.mp raysOrder).1 x hx
      · exact after x (List.mem_cons_of_mem _ hx) a ha
    change hull (p :: scanFrom (push c stack) rest) = _
    rw [ih _ new (List.pairwise_cons.mp raysOrder).2 later]
    calc
      _ = hull ((p::c::stack)++rest) := hull_append_congr (push_hull p c stack order hc)
      _ = _ := hull_congr (by intro x; simp [or_left_comm, or_comm, or_assoc])

theorem scanSorted_hull (p : Point K) (rays : List (Point K))
    (sorted : rays.Pairwise fun a b => 0 < orient p a b) :
    hull (scanSorted p rays) = hull (p::rays) := by
  rw [scanSorted, hull_congr (b := p :: scanFrom [] rays) (by intro x; simp)]
  exact scanFrom_hull p [] rays (by simp [RayStack]) sorted (by simp [After])

/-- Internal consecutive triples of the reverse stack have strict left turns. -/
def LeftTurns : List (Point K) → Prop
  | c::b::a::rest => 0 < orient a b c ∧ LeftTurns (b::a::rest)
  | _ => True

theorem push_turns (c : Point K) (stack : List (Point K)) (turns : LeftTurns stack) :
    LeftTurns (push c stack) := by
  induction stack with
  | nil => trivial
  | cons b tail ih =>
    cases tail with
    | nil => trivial
    | cons a rest =>
      rw [push]
      split
      · exact ⟨by assumption,turns⟩
      · cases rest with
        | nil => exact ih True.intro
        | cons z zs => exact ih turns.2

theorem scan_turns (stack rays : List (Point K)) (turns : LeftTurns stack) :
    LeftTurns (scanFrom stack rays) := by
  induction rays generalizing stack with
  | nil => exact turns
  | cons c rest ih => exact ih _ (push_turns c stack turns)

def popCount (c : Point K) : List (Point K) → ℕ
  | b::a::rest => if 0 < orient a b c then 0 else popCount c (a::rest)+1
  | _ => 0

theorem push_count (c : Point K) (stack : List (Point K)) :
    (push c stack).length + popCount c stack = stack.length+1 := by
  induction stack with
  | nil => rfl
  | cons b tail ih =>
    cases tail with
    | nil => rfl
    | cons a rest =>
      rw [push,popCount]
      split
      · simp
      · simp only [List.length_cons] at ih ⊢
        omega

def scanPopCount (stack : List (Point K)) : List (Point K) → ℕ
  | [] => 0
  | c::rest => popCount c stack + scanPopCount (push c stack) rest

theorem scan_pop_count (stack rays : List (Point K)) :
    (scanFrom stack rays).length + scanPopCount stack rays = stack.length + rays.length := by
  induction rays generalizing stack with
  | nil => simp [scanFrom,scanPopCount]
  | cons c rest ih =>
    change (scanFrom (push c stack) rest).length +
      (popCount c stack + scanPopCount (push c stack) rest) = _
    have h := ih (push c stack)
    have k := push_count c stack
    simp only [List.length_cons]
    omega

end CLRS.ComputationalGeometry.Graham
