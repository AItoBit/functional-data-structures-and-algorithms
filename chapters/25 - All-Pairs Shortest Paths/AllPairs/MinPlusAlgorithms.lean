import AllPairs.MinPlus
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.VecNotation

namespace CLRS.AllPairs.MinPlus

abbrev Indexed (n : ℕ) := Vector (Vector Dist n) n

def read (a : Indexed n) : Matrix n := fun i j => (a.get i).get j

def pack (a : Matrix n) : Indexed n := Vector.ofFn fun i => Vector.ofFn (a i)

@[simp] theorem read_pack (a : Matrix n) : read (pack a) = a := by
  funext i j
  simp [read,pack,Vector.get]

def indexedProduct (a b : Indexed n) : Indexed n := pack (product (read a) (read b))

@[simp] theorem indexedProduct_spec (a b : Indexed n) :
    read (indexedProduct a b) = product (read a) (read b) := read_pack _

def slowIndexed (a : Indexed n) : ℕ → Indexed n
  | 0 => pack identity
  | k+1 => indexedProduct (slowIndexed a k) a

def squaresIndexed (a : Indexed n) : ℕ → Indexed n
  | 0 => a
  | k+1 => let d := squaresIndexed a k; indexedProduct d d

theorem slowIndexed_eq (a : Indexed n) (k : ℕ) :
    read (slowIndexed a k) = slow (read a) k := by
  induction k with
  | zero => exact read_pack _
  | succ k ih => simp [slowIndexed,slow,ih]

theorem squaresIndexed_eq (a : Indexed n) (k : ℕ) :
    read (squaresIndexed a k) = squares (read a) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [squaresIndexed,squares,ih]

def fast (a : Indexed n) : Indexed n :=
  squaresIndexed a (Nat.clog 2 (n-1))

theorem fast_bounded (a : Indexed n) :
    Bounded (read a) (read (fast a)) (2^(Nat.clog 2 (n-1))) := by
  rw [fast,squaresIndexed_eq]
  exact square_spec _ _

/-- Apply the all-pairs product to the row for a single source. -/
def vectorStep (d : Fin n → Dist) (a : Matrix n) (j : Fin n) : Dist :=
  best (fun k => d k + a k j) (List.finRange n)

def vectorRun (a : Matrix n) (s : Fin n) : ℕ → Fin n → Dist
  | 0 => identity s
  | k+1 => vectorStep (vectorRun a s k) a

theorem vectorRun_eq (a : Matrix n) (s : Fin n) (k : ℕ) :
    vectorRun a s k = slow a k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp [vectorRun,vectorStep,slow,product,ih]

def innerProbes (n k : ℕ) : ℕ := k*(n^3)

theorem fast_probe_budget (n : ℕ) :
    innerProbes n (Nat.clog 2 (n-1)) ≤ n^3*(Nat.log 2 (n-1)+1) := by
  unfold innerProbes
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  exact (Nat.lt_pow_succ_log_self (by decide) _).le

/-- Return the pivot giving the least of the finite matrix-product terms. -/
def bestPivot (f : α → Dist) : List α → Option α
  | [] => none
  | x :: xs =>
    match bestPivot f xs with
    | none => if f x = ⊤ then none else some x
    | some y => if f x ≤ f y then some x else some y

theorem bestPivot_spec (f : α → Dist) (xs : List α) :
    match bestPivot f xs with
    | none => best f xs = ⊤
    | some x => x ∈ xs ∧ f x = best f xs ∧ f x ≠ ⊤ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : bestPivot f xs with
    | none =>
      rw [h] at ih
      dsimp only [bestPivot,best]
      rw [h,ih,min_eq_left le_top]
      by_cases e : f x = ⊤ <;> simp [e]
    | some y =>
      rw [h] at ih
      obtain ⟨ym,yv,finite⟩ := ih
      by_cases le : f x ≤ f y
      · have nt : f x ≠ ⊤ := fun e => finite (by simp [e] at le; exact le)
        simp [bestPivot,best,h,le,← yv,min_eq_left le,nt]
      · simp [bestPivot,best,h,le,← yv,min_eq_right (le_of_not_ge le),ym,finite]

/-- At each multiplication, retain the minimizing last-edge pivot. This
recovers a route for the same bounded-length problem as `slow`. -/
def route (a : Matrix n) (i : Fin n) : ℕ → Fin n → Option (List (Fin n))
  | 0, j => if i = j then some [i] else none
  | k+1, j => do
    let pivot ← bestPivot (fun t => slow a k i t + a t j) (List.finRange n)
    let p ← route a i k pivot
    some (p ++ [j])

inductive RouteCost (a : Matrix n) : Fin n → Fin n → List (Fin n) → ℤ → Prop
  | start (i : Fin n) : RouteCost a i i [i] 0
  | next {i k j : Fin n} {p : List (Fin n)} {x y : ℤ} :
      RouteCost a i k p x → a k j = (y : Dist) → RouteCost a i j (p++[j]) (x+y)

theorem route_correct (a : Matrix n) (i j : Fin n) (k : ℕ) (cost : ℤ)
    (finite : slow a k i j = (cost : Dist)) :
    ∃ p, route a i k j = some p ∧ p.length = k+1 ∧ RouteCost a i j p cost := by
  induction k generalizing j cost with
  | zero =>
    by_cases ij : i = j
    · subst j
      have z : cost = 0 := by simpa [slow,identity,eq_comm] using finite
      subst cost
      exact ⟨[i],by simp [route],rfl,.start _⟩
    · simp [slow,identity,ij] at finite
  | succ k ih =>
    let f := fun t => slow a k i t + a t j
    have e : best f (List.finRange n) = (cost : Dist) := finite
    have p := bestPivot_spec f (List.finRange n)
    cases ep : bestPivot f (List.finRange n) with
    | none => rw [ep,e] at p; simp at p
    | some pivot =>
      rw [ep] at p
      have total : f pivot = (cost : Dist) := p.2.1.trans e
      have left : slow a k i pivot ≠ ⊤ := by
        intro h
        simp [f,h] at total
      have right : a pivot j ≠ ⊤ := by
        intro h
        simp [f,h] at total
      obtain ⟨x,hx⟩ := WithTop.ne_top_iff_exists.mp left
      obtain ⟨y,hy⟩ := WithTop.ne_top_iff_exists.mp right
      have sum : x+y = cost := by
        dsimp [f] at total
        rw [← hx,← hy] at total
        exact_mod_cast total
      obtain ⟨vs,walk,len,cert⟩ := ih pivot x hx.symm
      refine ⟨vs++[j], ?_, by simp [len], sum ▸ cert.next hy.symm⟩
      simp only [route,show bestPivot (fun t => slow a k i t + a t j) (List.finRange n) =
        some pivot from ep,Option.bind_eq_bind,Option.bind,walk]

def predecessor (a : Matrix n) (i : Fin n) (k : ℕ) (j : Fin n) : Option (Fin n) :=
  (route a i k j).bind fun p => p.dropLast.getLast?

def figure251 : Matrix 5 :=
  ![![0,↑(3:ℤ),↑(8:ℤ),⊤,↑(-4:ℤ)], ![⊤,0,⊤,↑(1:ℤ),↑(7:ℤ)],
    ![⊤,↑(4:ℤ),0,⊤,⊤], ![↑(2:ℤ),⊤,↑(-5:ℤ),0,⊤], ![⊤,⊤,⊤,↑(6:ℤ),0]]

def figure252 : Matrix 6 := fun i j =>
  if i = j then 0 else
    (([(1,0,1),(2,1,2),(3,0,-4),(0,4,-1),(1,3,2),(4,1,7),
      (3,4,3),(5,1,5),(5,2,10),(2,5,-8)] : List (ℕ × ℕ × ℤ)).find? fun e =>
        e.1 == i.val && e.2.1 == j.val).elim ⊤ (fun e => ↑e.2.2)

def figureSlow : List (List (List Dist)) :=
  [0,1,2,3,4,5].map fun k =>
    (List.finRange 6).map fun i => (List.finRange 6).map (slow figure252 k i)

def figureFast : List (List (List Dist)) :=
  [0,1,2,3].map fun k =>
    (List.finRange 6).map fun i => (List.finRange 6).map (squares figure252 k i)

end CLRS.AllPairs.MinPlus
