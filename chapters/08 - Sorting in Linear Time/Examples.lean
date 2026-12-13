import Linear

open CLRS.Linear

def main : IO Unit := do
  let keys : List (Fin 7) := [6,0,2,0,1,3,4,6,1,3,2]
  let counted := (Count.sort id keys).map Fin.val
  unless counted == [0,0,1,1,2,2,3,3,4,6,6] do
    throw (IO.userError "Unexpected counting-sort result")
  IO.println counted
  let letters := Radix.counted (b:=128) (by decide) Radix.wordKey 3 Radix.exerciseWords
  unless letters == ["BAR","BIG","BOX","COW","DIG","DOG","EAR","FOX","MOB","NOW","ROW","RUG","SEA","TAB","TAR","TEA"] do
    throw (IO.userError "Unexpected radix result")
  IO.println letters
  let a : Fin 10 → ℕ := fun i => Average.sample i.val
  let recovered := Average.finish (k:=2) (by decide) a
  unless recovered == [1,2,3,4,5,6,7,8,9,10] do
    throw (IO.userError "Unexpected merge of stride-sorted lanes")
  IO.println recovered
  let buckets := (Bucket.sortArray id Bucket.tenth Bucket.exerciseInput).map Fin.val
  unless buckets == [13,16,20,39,42,53,64,71,79,89] do
    throw (IO.userError "Unexpected bucket-sort result")
  IO.println buckets
