import Mathlib.Data.List.Basic

/-! A sparse functional version of CLRS Chapter 20.3. Width is the
number of bits in a key. An absent cluster represents an empty subtree.
An association list implements the cluster table. -/
namespace CLRS.VEB.VanEmdeBoas

inductive Tree where
  | empty
  | node (min max : ℕ) (summary : Tree) (clusters : List (ℕ × Tree))
  deriving Inhabited, Repr

def minimum : Tree → Option ℕ
  | .empty => none
  | .node a _ _ _ => some a

def maximum : Tree → Option ℕ
  | .empty => none
  | .node _ b _ _ => some b

def singleton (x : ℕ) : Tree := .node x x .empty []

def cluster : List (ℕ × Tree) → ℕ → Tree
  | [], _ => .empty
  | (i,t)::ts, j => if i = j then t else cluster ts j

def setCluster (ts : List (ℕ × Tree)) (i : ℕ) (t : Tree) : List (ℕ × Tree) :=
  match t with
  | .empty => ts.filter fun p => p.1 != i
  | _ => (i,t) :: ts.filter fun p => p.1 != i

@[simp] theorem cluster_filtered (ts : List (ℕ × Tree)) (i j : ℕ) :
    cluster (ts.filter fun p => p.1 != i) j = if i = j then .empty else cluster ts j := by
  induction ts with
  | nil => by_cases h : i = j <;> simp [cluster,h]
  | cons p ps ih =>
    rcases p with ⟨k,t⟩
    by_cases h : i = j
    · subst j
      by_cases e : k = i <;> simp [cluster,e,ih]
    · by_cases e : k = i
      · subst k
        simp [cluster,ih,h]
      · simp [cluster,ih,e,h]

theorem cluster_set (ts : List (ℕ × Tree)) (i j : ℕ) (t : Tree) :
    cluster (setCluster ts i t) j = if i = j then t else cluster ts j := by
  cases t <;> by_cases h : i = j <;> simp [setCluster,cluster, h]

def lowWidth (w : ℕ) : ℕ := w/2
def highWidth (w : ℕ) : ℕ := w-w/2
def base (w : ℕ) : ℕ := 2 ^ lowWidth w
def high (w x : ℕ) : ℕ := x / base w
def low (w x : ℕ) : ℕ := x % base w
def index (w h l : ℕ) : ℕ := h * base w + l

theorem lowWidth_lt {w : ℕ} (h : 1 < w) : lowWidth w < w := by
  unfold lowWidth
  omega

theorem highWidth_lt {w : ℕ} (h : 1 < w) : highWidth w < w := by
  unfold highWidth
  omega

theorem base_pos (w : ℕ) : 0 < base w := Nat.pow_pos (by decide)

theorem index_high_low (w x : ℕ) : index w (high w x) (low w x) = x := by
  unfold index high low
  simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x (base w)

theorem low_lt_base (w x : ℕ) : low w x < base w := Nat.mod_lt _ (base_pos _)

theorem high_index (w i j : ℕ) (h : j < base w) : high w (index w i j) = i := by
  unfold high index
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (base_pos w), Nat.div_eq_of_lt h]
  omega

theorem low_index (w i j : ℕ) (h : j < base w) : low w (index w i j) = j := by
  simp [low,index,Nat.mul_mod_right,Nat.mod_eq_of_lt h]

theorem split_pow (w : ℕ) : 2^w = base w * 2^highWidth w := by
  unfold base lowWidth highWidth
  rw [← Nat.pow_add]
  congr 1
  omega

theorem high_lt (w x : ℕ) (h : x < 2^w) : high w x < 2^highWidth w := by
  rw [split_pow,Nat.mul_comm] at h
  exact (Nat.div_lt_iff_lt_mul (base_pos _)).mpr h

def member (w : ℕ) (t : Tree) (x : ℕ) : Bool :=
  match t with
  | .empty => false
  | .node a b _ ts =>
    if x = a ∨ x = b then true
    else if _h : 1 < w then member (lowWidth w) (cluster ts (high w x)) (low w x)
    else false
termination_by w
decreasing_by exact lowWidth_lt _h

def successor (w : ℕ) (t : Tree) (x : ℕ) : Option ℕ :=
  match t with
  | .empty => none
  | .node a b s ts =>
    if _h : 1 < w then
      if x < a then some a
      else
        let c := cluster ts (high w x)
        match c with
        | .node _ maxLow _ _ =>
          if low w x < maxLow then
            (successor (lowWidth w) c (low w x)).map (index w (high w x))
          else
            (successor (highWidth w) s (high w x)).bind fun j =>
              (minimum (cluster ts j)).map (index w j)
        | .empty =>
          (successor (highWidth w) s (high w x)).bind fun j =>
            (minimum (cluster ts j)).map (index w j)
    else if x < a then some a
    else if x < b then some b else none
termination_by w
decreasing_by all_goals first | exact lowWidth_lt _h | exact highWidth_lt _h

def predecessor (w : ℕ) (t : Tree) (x : ℕ) : Option ℕ :=
  match t with
  | .empty => none
  | .node a b s ts =>
    if _h : 1 < w then
      if b < x then some b
      else
        let c := cluster ts (high w x)
        match c with
        | .node minLow _ _ _ =>
          if minLow < low w x then
            (predecessor (lowWidth w) c (low w x)).map (index w (high w x))
          else
            ((predecessor (highWidth w) s (high w x)).bind fun j =>
              (maximum (cluster ts j)).map (index w j)).or (if a < x then some a else none)
        | .empty =>
          ((predecessor (highWidth w) s (high w x)).bind fun j =>
            (maximum (cluster ts j)).map (index w j)).or (if a < x then some a else none)
    else if b < x then some b
    else if a < x then some a else none
termination_by w
decreasing_by all_goals first | exact lowWidth_lt _h | exact highWidth_lt _h

/-- CLRS insertion expects a key in the universe that is not already present. -/
def insert (w : ℕ) (t : Tree) (x : ℕ) : Tree :=
  match t with
  | .empty => singleton x
  | .node a b s ts =>
    let newMin := min a x
    let y := max a x
    let newMax := max b x
    if _h : 1 < w then
      let i := high w y
      let j := low w y
      let c := cluster ts i
      match c with
      | .empty => .node newMin newMax (insert (highWidth w) s i) (setCluster ts i (singleton j))
      | .node _ _ _ _ => .node newMin newMax s (setCluster ts i (insert (lowWidth w) c j))
    else .node newMin newMax .empty []
termination_by w
decreasing_by all_goals first | exact lowWidth_lt _h | exact highWidth_lt _h

/-- CLRS deletion expects a present key. A cached singleton is cleared
directly, so deleting the last key in a cluster need not recurse into it. -/
def erase (w : ℕ) (t : Tree) (x : ℕ) : Tree :=
  match t with
  | .empty => .empty
  | .node a b s ts =>
    if a = b then .empty
    else if _h : 1 < w then
      let promoted :=
        if x = a then (minimum s).bind fun i => (minimum (cluster ts i)).map (index w i)
        else some x
      match promoted with
      | none => t
      | some y =>
        let newMin := if x = a then y else a
        let i := high w y
        let j := low w y
        let c := cluster ts i
        let (s',c') :=
          if minimum c = maximum c then (erase (highWidth w) s i,.empty)
          else (s,erase (lowWidth w) c j)
        let ts' := setCluster ts i c'
        let newMax :=
          if y = b then
            ((maximum s').bind fun k => (maximum (cluster ts' k)).map (index w k)).getD newMin
          else b
        .node newMin newMax s' ts'
    else singleton (if x = a then b else a)
termination_by w
decreasing_by all_goals first | exact lowWidth_lt _h | exact highWidth_lt _h

def insertSet (w : ℕ) (t : Tree) (x : ℕ) : Tree :=
  if x < 2^w && !(member w t x) then insert w t x else t

def eraseSet (w : ℕ) (t : Tree) (x : ℕ) : Tree :=
  if member w t x then erase w t x else t

end CLRS.VEB.VanEmdeBoas
