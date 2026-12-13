import Elementary

open CLRS.Elementary

def main : IO Unit := do
  let commands : List (Stack.Command Nat) := [.push 4, .push 1, .push 3, .pop, .push 8, .pop]
  unless (Stack.trace 6 (Stack.empty 0) commands).getLast? == some (2, [4,1,8,0,0,0]) do
    throw (IO.userError "Unexpected stack trace")
  unless (Queue.trace 6 (Queue.empty 0) commands).getLast? == some (3,5,[3,8]) do
    throw (IO.userError "Unexpected queue trace")
  let q := QueueFromStacks.enqueue (QueueFromStacks.enqueue QueueFromStacks.empty 5) 7
  match QueueFromStacks.dequeue q with
  | (.ok (5, t), 5) =>
    unless QueueFromStacks.contents t == [7] do
      throw (IO.userError "Unexpected remaining queue")
  | _ => throw (IO.userError "Unexpected two-stack queue pop")
  match StackFromQueues.pop ([4, 1, 3] : List Nat) with
  | (.ok (3, [4,1]), 5) => pure ()
  | _ => throw (IO.userError "Unexpected two-queue stack pop")
  unless BinaryTrees.parentPreorder BinaryTrees.exerciseCell (some 6) 8 ==
      [18, 12, 7, 4, 5, 10, 2, 21] do
    throw (IO.userError "Unexpected parent-cursor traversal")
  unless (ListHeap.merge ([1, 3, 5] : List Nat) [2,3,6]).1 == [1,2,3,5,6] do
    throw (IO.userError "Unexpected mergeable heap union")
  let (compacted, steps) := Objects.compactify Objects.interleaved 2
  unless Objects.traverse compacted.memory 2 compacted.head == [13,4] &&
      compacted.free == some 3 && compacted.memory.next 3 == some 2 && steps == 2 do
    throw (IO.userError "Unexpected compacted record layout")
  let scrambled : CompactSearch.Compact Nat 4 :=
    { key := fun i => ([6,3,9,1] : List Nat)[i.val]!
      next := fun i => if i = 3 then some 1 else if i = 1 then some 0 else
        if i = 0 then some 2 else none
      first := some 3 }
  unless CompactSearch.execute scrambled 6 [0,2,3,1] scrambled.first == (some 0,1) do
    throw (IO.userError "Unexpected compact-search result")
  IO.println "All eight data-structure examples passed."
