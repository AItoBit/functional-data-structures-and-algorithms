import Augment

open CLRS.Augment

def main : IO Unit := do
  let s : Spec Nat Nat := OrderStatistics.sizeSpec
  let t := ([26,17,41,14,21,30,47,19,23,35] : List Nat).foldl (fun u x => insert s x u) .empty
  unless summary s t == 10 && (OrderStatistics.select t 2).1 == some 19 do
    throw (IO.userError "Unexpected augmented rank selection")
  let t' := erase s 19 t
  unless summary s t' == 9 && (OrderStatistics.select t' 2).1 == some 21 do
    throw (IO.userError "Unexpected summary after deletion")
  unless (Josephus.linked 7 3).1 == [3,6,2,7,5,1,4] do
    throw (IO.userError "Unexpected Josephus elimination order")
  unless (Josephus.fast 7 3).1 == [3,6,2,7,5,1,4] do
    throw (IO.userError "Unexpected rank/delete Josephus order")
  let g := ([1,5,9,15,18,22] : List Int).foldl (fun u x => MinGap.insertKey x u) .empty
  unless decide (MinGap.minGap g = ((3 : Int) : WithTop Int)) do
    throw (IO.userError "Unexpected minimum gap")
  let segments : List MaximumOverlap.Tagged :=
    [(1, ⟨0,3,by decide⟩), (2, ⟨2,4,by decide⟩), (3, ⟨4,6,by decide⟩)]
  let pm := segments.foldl (fun u x => MaximumOverlap.insertInterval x u) .empty
  unless MaximumOverlap.findPOM pm == some 2 do
    throw (IO.userError "Unexpected point of maximum overlap")
  unless (CountPairs.countChordsWithSort ([⟨1,4⟩,⟨2,5⟩,⟨3,6⟩] : List (CountPairs.Chord Nat))).1 == 3 do
    throw (IO.userError "Unexpected crossing count")
  let rectangles : Fin 2 → RectangleSweep.Rectangle Nat :=
    fun i => if i = 0 then ⟨0,9,0,9⟩ else ⟨1,2,1,2⟩
  unless (RectangleSweep.detectWithSort rectangles).1 do
    throw (IO.userError "Rectangle containment went undetected")
  IO.println "All eight augmented-data-structure examples passed."
