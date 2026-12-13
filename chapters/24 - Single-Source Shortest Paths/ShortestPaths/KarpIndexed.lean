import ShortestPaths.KarpZero

namespace CLRS.ShortestPaths.Karp
open Bellman

abbrev Row (n : ℕ) := Vector (Option ℤ) n

def updateExact (d : Row n) (e : Arc n) (r : Row n) : Row n :=
  r.set e.dst (best (extend (d.get e.src) e.weight) (r.get e.dst)) e.dst.isLt

def stepIndexed (es : List (Arc n)) (d : Row n) : Row n :=
  es.foldr (updateExact d) (Vector.replicate n none)

theorem get_update (d r : Row n) (e : Arc n) (v : Fin n) :
    (updateExact d e r).get v =
      if e.dst = v then best (extend (d.get e.src) e.weight) (r.get v) else r.get v := by
  by_cases h : e.dst = v
  · have eq : e.dst.val = v.val := congrArg Fin.val h
    simp [updateExact,Vector.get,Vector.getElem_set,eq,h]
  · have ne : e.dst.val ≠ v.val := fun e => h (Fin.ext e)
    simp [updateExact,Vector.get,Vector.getElem_set,ne,Ne.symm ne,h]

theorem stepIndexed_eq (es : List (Arc n)) (d : Row n) (v : Fin n) :
    (stepIndexed es d).get v = exactStep es d.get v := by
  induction es with
  | nil => simp [stepIndexed,exactStep,Vector.get]
  | cons e es ih =>
    change (updateExact d e (stepIndexed es d)).get v = _
    rw [get_update,ih]
    rfl

def tableIndexed (es : List (Arc n)) (s : Fin n) : ℕ → List (Row n)
  | 0 => [Vector.ofFn (initial s)]
  | k+1 =>
    let rows := tableIndexed es s k
    stepIndexed es (rows.head?.getD (Vector.ofFn (initial s))) :: rows

theorem tableIndexed_eq (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    (tableIndexed es s k).map Vector.get = exactTable es s k := by
  have init : (Vector.ofFn (initial s)).get = initial s := by
    funext x
    simp [Vector.get]
  induction k with
  | zero => simp [exactTable,tableIndexed,init]
  | succ k ih =>
    let rows := tableIndexed es s k
    have head : (rows.head?.getD (Vector.ofFn (initial s))).get =
          (exactTable es s k).head?.getD (initial s) := by
      rw [← ih]
      change _ = (rows.map Vector.get).head?.getD (initial s)
      cases rows <;> simp [init]
    simp only [tableIndexed,exactTable,List.map_cons,ih,List.cons.injEq,true_and,and_true]
    funext j
    rw [stepIndexed_eq]
    change exactStep es (rows.head?.getD (Vector.ofFn (initial s))).get j = _
    rw [head]

/-- Every step initializes n cells and scans each arc once. Evaluating
the ratios makes at most n² table lookups. -/
def candidateBudget (n m : ℕ) := n*(n+m)+n*n

theorem dense_enough_budget (n m : ℕ) (h : n ≤ m+1) :
    candidateBudget n m ≤ 3*n*(m+1) := by
  have a := Nat.mul_le_mul_left n h
  simp only [Nat.mul_add,Nat.mul_one] at a
  unfold candidateBudget
  rw [Nat.mul_add, Nat.mul_assoc 3 n, Nat.mul_add, Nat.mul_one]
  omega

end CLRS.ShortestPaths.Karp
