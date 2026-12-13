import Mathlib.Data.List.Sort

namespace CLRS.SpanningTrees.Problems

structure Edge where
  src : ℕ
  dst : ℕ
  weight : ℤ
  deriving DecidableEq, Repr

instance : BEq Edge where
  beq a b := decide (a = b)

instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := by intro a; exact decide_eq_true rfl

def incident (e : Edge) (u : ℕ) : Bool := e.src == u || e.dst == u
def other (e : Edge) (u : ℕ) : ℕ := if e.src == u then e.dst else e.src

def label (a : Array ℕ) (u : ℕ) : ℕ := a[u]?.getD u

def unionLabels (a : Array ℕ) (u v : ℕ) : Array ℕ :=
  let old := label a v
  let new := label a u
  if old = new then a else a.map fun k => if k = old then new else k

def components (n : ℕ) (es : List Edge) : Array ℕ :=
  es.foldl (fun labels e => unionLabels labels e.src e.dst) (List.range n).toArray

def connected (n : ℕ) (es : List Edge) : Bool :=
  if n = 0 then true else
    let a := components n es
    (List.range n).all fun u => label a u == label a 0

def sameComponent (n : ℕ) (es : List Edge) (u v : ℕ) : Bool :=
  let a := components n es
  label a u == label a v

/-- Reverse-delete, with an explicit connectivity oracle. -/
def reverseDelete (n : ℕ) (es : List Edge) : List Edge :=
  (es.mergeSort fun a b => b.weight ≤ a.weight).foldl (fun t e =>
    let smaller := t.erase e
    if connected n smaller then smaller else t) es

def arbitraryOrder (n : ℕ) (es : List Edge) : List Edge :=
  es.foldl (fun t e =>
    if sameComponent n t e.src e.dst then t else e :: t) []

/-- A simple path search. In the cycle-replacement algorithm its input
is a forest, so there is at most one simple path between an endpoint pair. -/
def findPath (es : List Edge) (target : ℕ) :
    ℕ → ℕ → List ℕ → Option (List Edge)
  | 0, u, _ => if u = target then some [] else none
  | fuel+1, u, seen =>
    if u = target then some []
    else es.findSome? fun e =>
      let v := other e u
      if incident e u && !(seen.contains v) && v != u then
        (findPath es target fuel v (u::seen)).map (e :: ·)
      else none

def heaviest (es : List Edge) : Option Edge :=
  es.foldl (fun acc e =>
    match acc with
    | none => some e
    | some a => some (if a.weight ≤ e.weight then e else a)) none

/-- Cycle replacement, choosing the largest edge of the cycle created by
adding the next edge. -/
def cycleReplace (n : ℕ) (es : List Edge) : List Edge :=
  es.foldl (fun t e =>
    match findPath t e.dst n e.src [] with
    | none => e :: t
    | some p => ((heaviest (e :: p)).map fun f => (e :: t).erase f).getD t) []

def weight (es : List Edge) : ℤ := (es.map Edge.weight).sum

def triangle : List Edge := [⟨0,1,1⟩,⟨1,2,3⟩,⟨0,2,2⟩]

theorem arbitrary_not_minimum :
    connected 3 (arbitraryOrder 3 triangle) = true ∧
    connected 3 [⟨0,1,1⟩,⟨0,2,2⟩] = true ∧
    weight [⟨0,1,1⟩,⟨0,2,2⟩] < weight (arbitraryOrder 3 triangle) := by
  decide

theorem cycle_example :
    weight (cycleReplace 3 triangle) = 3 := by decide

end CLRS.SpanningTrees.Problems
