import HashTables

open CLRS.HashTables

def main : IO Unit := do
  let direct := Direct.insert (Direct.empty : Direct.Table 8 Nat) 5 41
  unless Direct.search direct 5 == some 41 && (Direct.maximum direct).1 == some 5 do
    throw (IO.userError "Unexpected direct table")
  let garbage : Sparse.State 8 Nat := ⟨fun _ => 999, fun _ => some 7, fun _ => 999, 300⟩
  let sparse := Sparse.insert (Sparse.insert (Sparse.reset garbage) 5 41) 2 17
  let after := Sparse.erase sparse 5
  unless Sparse.lookup after 2 == some 17 && Sparse.lookup after 5 == none do
    throw (IO.userError "Unexpected sparse table after deletion")
  let chains := Chaining.build (fun k : Nat => k % 9) [5,28,19,15,20,33,12,17,10]
  unless Chaining.search (fun k => k % 9) chains 19 == (true,2) do
    throw (IO.userError "Unexpected chained search")
  unless ((OpenAddress.sampleSlots OpenAddress.sampleLinear).filter (fun s => match s with
      | .key _ => true
      | _ => false)).length == 9 do
    throw (IO.userError "Unexpected open addressing table")
  unless Perfect.figureKeys.map (Perfect.search Perfect.figureTable Perfect.figureOuter) ==
      Perfect.figureKeys.map some do
    throw (IO.userError "Unexpected perfect table")
  IO.println "All five hash-table examples passed."
