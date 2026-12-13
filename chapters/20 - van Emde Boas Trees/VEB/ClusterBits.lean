import VEB.Preliminary

namespace CLRS.VEB.ClusterBits

open Preliminary

structure Table (α : Type) where
  width : ℕ
  summary : Array Bool
  clusters : Array (Preliminary.Table α)

def empty (b : ℕ) : Table α :=
  ⟨b, Array.replicate b false, Array.replicate b (Preliminary.empty b)⟩

def cluster (t : Table α) (j : ℕ) : Preliminary.Table α :=
  t.clusters[j]?.getD #[]

def occupied (t : Table α) (j : ℕ) : Bool := t.summary[j]?.getD false

def values (t : Table α) (x : ℕ) := Preliminary.values (cluster t (x/t.width)) (x%t.width)

def insert (t : Table α) (x : ℕ) (p : α) : Table α :=
  let j := x/t.width
  let i := x%t.width
  let c := cluster t j
  if i < c.size then
    ⟨t.width,t.summary.setIfInBounds j true,
      t.clusters.setIfInBounds j (Preliminary.insert c i p)⟩
  else t

def eraseOne (t : Table α) (x : ℕ) : Table α :=
  let j := x/t.width
  let c := Preliminary.eraseOne (cluster t j) (x%t.width)
  ⟨t.width,t.summary.setIfInBounds j (c.any fun cell => !cell.isEmpty),
    t.clusters.setIfInBounds j c⟩

def lookup (t : Table α) (j i : ℕ) : ℕ := j*t.width+i

def minimum (t : Table α) : Option ℕ := do
  let j ← (scan (occupied t) 0 t.summary.size).1
  let i ← (Preliminary.minimum (cluster t j)).1
  some (lookup t j i)

def maximum (t : Table α) : Option ℕ := do
  let off ← (scan (fun i => occupied t (t.summary.size-1-i)) 0 t.summary.size).1
  let j := t.summary.size-1-off
  let i ← Preliminary.maximum (cluster t j)
  some (lookup t j i)

def successor (t : Table α) (x : ℕ) : Option ℕ :=
  let j := x/t.width
  let i := x%t.width
  ((Preliminary.successor (cluster t j) i).1.map (lookup t j)).or (do
    let j' ← (scan (occupied t) (j+1) (t.summary.size-(j+1))).1
    let i' ← (Preliminary.minimum (cluster t j')).1
    some (lookup t j' i'))

def predecessor (t : Table α) (x : ℕ) : Option ℕ :=
  let j := x/t.width
  let i := x%t.width
  ((Preliminary.predecessor (cluster t j) i).map (lookup t j)).or (do
    let k := min j t.summary.size
    let off ← (scan (fun i => occupied t (k-1-i)) 0 k).1
    let j' := k-1-off
    let i' ← Preliminary.maximum (cluster t j')
    some (lookup t j' i'))

theorem split_join (x b : ℕ) : x/b*b + x%b = x := by
  simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x b

theorem at_most_three_scans (localProbes summaryProbes nextProbes b : ℕ)
    (a : localProbes ≤ b) (s : summaryProbes ≤ b) (n : nextProbes ≤ b) :
    localProbes + summaryProbes + nextProbes ≤ 3*b := by omega

def figure : Table Unit :=
  [2,3,4,5,7,14,15].foldl (fun t x => insert t x ()) (empty 4)

theorem example_queries :
    minimum figure = some 2 ∧ maximum figure = some 15 ∧ successor figure 7 = some 14 ∧
      predecessor figure 14 = some 7 := by decide

end CLRS.VEB.ClusterBits
