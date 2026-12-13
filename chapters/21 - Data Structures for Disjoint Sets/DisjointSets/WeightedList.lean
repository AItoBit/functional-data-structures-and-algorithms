import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace CLRS.DisjointSets.WeightedList

structure Group where
  members : List ℕ
  size : ℕ
  deriving Repr

structure State where
  representative : Array ℕ
  groups : Array Group
  deriving Repr

def empty : State := ⟨#[], #[]⟩

/-- Handles are consecutive natural numbers. Each handle stores a direct
reference to its representative, and each live set records its size. -/
def makeSet (s : State) : State :=
  let i := s.representative.size
  ⟨s.representative.push i, s.groups.push ⟨[i],1⟩⟩

def findSet (s : State) (x : ℕ) : Option ℕ := s.representative[x]?

def redirect (target : ℕ) : Array ℕ → List ℕ → Array ℕ
  | a, [] => a
  | a, x :: xs => redirect target (a.setIfInBounds x target) xs

def combine (s : State) (big small : ℕ) (g h : Group) : State × ℕ :=
  (⟨redirect big s.representative h.members,
      (s.groups.setIfInBounds big ⟨g.members++h.members,g.size+h.size⟩).setIfInBounds small ⟨[],0⟩⟩,
    h.members.length)

/-- Ties retain the first operand's representative. Work counts the
representative-pointer rewrites, plus a constant-size splice per union
in the linked representation. -/
def union (s : State) (x y : ℕ) : State × ℕ :=
  match findSet s x, findSet s y with
  | some a, some b =>
    if a = b then (s,0)
    else match s.groups[a]?, s.groups[b]? with
      | some g, some h => if h.size ≤ g.size then combine s a b g h else combine s b a h g
      | _,_ => (s,0)
  | _,_ => (s,0)

theorem redirect_size (target : ℕ) (a : Array ℕ) (xs : List ℕ) :
    (redirect target a xs).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [redirect,ih]

theorem redirect_in (target : ℕ) (a : Array ℕ) (xs : List ℕ) (x : ℕ)
    (hx : x < a.size) (mem : x ∈ xs) :
    (redirect target a xs)[x]? = some target := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · induction ys generalizing a with
      | nil => simp [redirect,hx]
      | cons z zs _ =>
        have e : (a.setIfInBounds x target)[x]? = some target := by simp [hx]
        have keep {r : Array ℕ} (p : r[x]? = some target) (ys : List ℕ) :
            (redirect target r ys)[x]? = some target := by
          induction ys generalizing r with
          | nil => exact p
          | cons z zs ih =>
            apply ih
            by_cases h : x = z
            · subst z
              have hx' : x < r.size := by
                by_contra! h
                simp [Array.getElem?_eq_none h] at p
              simp [hx']
            · simpa [h, Ne.symm h] using p
        exact keep e (z::zs)
    · apply ih
      · simpa using hx
      · exact m

theorem union_rewrites (s : State) (x y : ℕ) (a b : ℕ) (g h : Group)
    (ax : findSet s x = some a) (byy : findSet s y = some b) (ne : a ≠ b)
    (ga : s.groups[a]? = some g) (hb : s.groups[b]? = some h)
    (gs : g.members.length = g.size) (hs : h.members.length = h.size) :
    (union s x y).2 = min g.size h.size := by
  by_cases le : h.size ≤ g.size
  · simp [union,ax,byy,ne,ga,hb,le,combine,hs,min_eq_right le]
  · simp [union,ax,byy,ne,ga,hb,le,combine,gs,min_eq_left (Nat.le_of_not_ge le)]

inductive History
  | singleton
  | merge (left right : History)

def History.size : History → ℕ
  | .singleton => 1
  | .merge l r => l.size+r.size

def History.work : History → ℕ
  | .singleton => 0
  | .merge l r => l.work + r.work + min l.size r.size

theorem History.positive (t : History) : 0 < t.size := by
  induction t <;> simp [History.size] at * ; omega

theorem log_increases (a b : ℕ) (ha : 0 < a) (h : a ≤ b) :
    Nat.log 2 a + 1 ≤ Nat.log 2 (a+b) := by
  have q : Nat.log 2 (a*2) ≤ Nat.log 2 (a+b) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by decide : 1 < 2) (by omega)] at q
  exact q

theorem charge (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a*Nat.log 2 a + b*Nat.log 2 b + min a b ≤ (a+b)*Nat.log 2 (a+b) := by
  have step (x y : ℕ) (hx : 0 < x) (le : x ≤ y) :
      x*Nat.log 2 x + y*Nat.log 2 y + x ≤ (x+y)*Nat.log 2 (x+y) := by
    have e := Nat.mul_le_mul_left x (log_increases x y hx le)
    have f := Nat.mul_le_mul_left y (Nat.log_mono_right (b:=2) (show y ≤ x+y by omega))
    rw [Nat.mul_add] at e
    simp only [Nat.mul_one] at e
    rw [Nat.add_mul]
    omega
  by_cases h : a ≤ b
  · simpa [min_eq_left h] using step a b ha h
  · have le := Nat.le_of_not_ge h
    simpa [Nat.add_comm, min_eq_right le] using step b a hb le

theorem History.aggregate (t : History) : t.work ≤ t.size * Nat.log 2 t.size := by
  induction t with
  | singleton => simp [History.work, History.size]
  | merge l r il ir =>
    have h := charge l.size r.size l.positive r.positive
    simp only [History.work,History.size]
    omega

def exercisePairs : List (ℕ × ℕ) :=
  [(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),
    (1,3),(5,7),(9,11),(13,15),(1,5),(11,13),(1,10)]

def exerciseState : State :=
  exercisePairs.foldl (fun s (x,y) => (union s x y).1) ((List.range 17).foldl (fun s _ => makeSet s) empty)

theorem exercise_representatives :
    (findSet exerciseState 2, findSet exerciseState 9) = (some 1, some 1) := by decide

end CLRS.DisjointSets.WeightedList
