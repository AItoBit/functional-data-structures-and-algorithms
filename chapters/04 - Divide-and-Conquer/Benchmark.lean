import Divide.Subarray

/-! Exercise 4.1-3. Run `lake env lean --run Benchmark.lean` after building.
Each time is a median of seven batches, reported as nanoseconds per call.
Trial order alternates and both answers are checked against the linear scan.
The crossover is the first tested length with three consecutive wins.
The hybrid uses brute force for shorter subproblems. -/

open CLRS.Divide.Subarray
namespace Benchmark

def input (n seed : ℕ) : Array ℤ :=
  Array.ofFn fun i : Fin n =>
    Int.ofNat (((seed+19) * (i.val+41) * (i.val+17) + 71*i.val) % 211) - 105

abbrev Solver := (ℕ → ℤ) → ℕ → ℕ → Segment ℤ

def batch (algorithm : Solver) (samples : Array (Array ℤ)) (n : ℕ) : IO (ℕ × ℤ) := do
  let mut checksum : ℤ := 0
  let start ← IO.monoNanosNow
  for a in samples do
    let s := algorithm (fun i => a.getD i 0) 0 n
    checksum := checksum + s.value
  let finish ← IO.monoNanosNow
  return ((finish-start) / samples.size, checksum)

def compareAt (n cutoff : ℕ) : IO (ℕ × ℕ) := do
  let samples := Array.ofFn fun i : Fin 12 => input n i.val
  for a in samples do
    let A := fun i => a.getD i 0
    let reference := (linear A 0 n).value
    unless (brute A 0 n).value = reference && (solve cutoff A 0 n).value = reference do
      throw <| IO.userError s!"incorrect answer at size {n}"
  let mut base : Array ℕ := #[]
  let mut trial : Array ℕ := #[]
  for j in [0:7] do
    let swap := j % 2 = 1
    let (a,x) ← batch (if swap then solve cutoff else brute) samples n
    let (b,y) ← batch (if swap then brute else solve cutoff) samples n
    unless x = y do throw <| IO.userError "inconsistent checksum"
    base := base.push (if swap then b else a)
    trial := trial.push (if swap then a else b)
  return (base.qsort[3]!,trial.qsort[3]!)

def findCrossover (cutoff : ℕ) : IO (Option ℕ) := do
  let mut streak := 0
  for n in [max 2 cutoff:97] do
    let (b,t) ← compareAt n cutoff
    IO.println s!"{cutoff},{n},{b},{t}"
    streak := if t < b then streak+1 else 0
    if streak = 3 then return some (n-2)
  return none

end Benchmark

def main : IO Unit := do
  IO.println "cutoff,n,brute_ns,recursive_ns"
  let some n ← Benchmark.findCrossover 0
    | IO.println "No crossover on the test range"
  let hybrid ← Benchmark.findCrossover n
  IO.println s!"Original crossover {n}, hybrid crossover {hybrid}"
