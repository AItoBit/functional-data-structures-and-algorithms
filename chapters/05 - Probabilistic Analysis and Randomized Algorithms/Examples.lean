import Prob

/-! Run deterministic examples with `lake env lean --run Examples.lean`.
The supplied tapes make retries and repeated probes reproducible. -/

open CLRS.Prob

def main : IO Unit := do
  let ranks : Fin 10 → ℕ := ![5,2,1,8,4,7,10,9,3,6]
  let hires := (Hiring.run 10 ranks).2
  unless hires == 3 do throw <| IO.userError "Unexpected record count"
  IO.println s!"Hiring on the ten-candidate example made {hires} hires."
  let tape : Fin 2 → Bits.Word (Bits.width (Bits.size 3 7)) :=
    fun t i => if t = 0 ∨ i.val = 1 then 1 else 0
  let result := Bits.random 3 7 (by decide) 2 tape
  unless result == some (1,5) do throw <| IO.userError "Unexpected interval result"
  IO.println s!"The interval sampler returned {repr result} (retries, value)."
  let bit := Biased.unbiased 2 ![(true,true),(false,true)]
  unless bit == some (1,false) do throw <| IO.userError "Unexpected extracted bit"
  IO.println s!"The extractor returned {repr bit} (retries, bit)."
  let keys : Fin 4 → ℕ := ![36,3,62,19]
  let order := (List.finRange 4).map fun i => (Shuffle.sortBy keys i).val + 1
  unless order == [2,4,1,3] do throw <| IO.userError "Priority order mismatch"
  IO.println s!"Priority sorting gave the one-based order {order}."
  let sample := Sample.run 3 2 (((),1),1)
  unless sample.1 == {1,4} && sample.2 == 2 do throw <| IO.userError "Sample mismatch"
  IO.println s!"Sampling two of five used {sample.2} draws and selected zero-based indices 1 and 4."
  let cutoffs := [2,3,4,5,6,10,20,50,100,1000].map fun n => (n,Online.exactCutoff n)
  unless cutoffs.map Prod.snd == [1,1,1,2,2,3,7,18,37,368] do
    throw <| IO.userError "Online cutoff mismatch"
  IO.println s!"Optimal (candidates, skipped) pairs are {repr cutoffs}."
  let xs : Fin 3 → ℕ := ![7,4,8]
  let draws : List (Fin 3) := [0,0,2,1,1]
  let hit := Search.randomSearch xs 4 draws
  let miss := Search.randomSearch xs 9 draws
  let partialRun := Search.randomSearch xs 4 [0,0,2]
  unless hit.answer == some 1 && hit.probes == 4 && miss.answer == none &&
      miss.left == ∅ && miss.probes == 4 && partialRun.left == {1} do
    throw <| IO.userError "Unexpected search report"
  IO.println s!"Search found 4 at index 1 in {hit.probes} probes and ruled out 9 in {miss.probes}."
