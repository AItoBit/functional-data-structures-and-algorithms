import SearchTrees

open CLRS.SearchTrees

def main : IO Unit := do
  let keys : List Nat := [10,4,1,5,17,16,21]
  let t := TreeSort.build keys .empty
  unless iterativeInorder t == [1,4,5,10,16,17,21] do
    throw (IO.userError "Unexpected inorder traversal")
  unless (Query.search 5 t []).1.isSome do
    throw (IO.userError "Search missed an existing key")
  unless inorder (Update.delete .successor 10 t) == [1,4,5,16,17,21] do
    throw (IO.userError "Unexpected deletion result")
  unless Radix.sort [[true], [], [false,true], [false]] == [[], [false], [false,true], [true]] do
    throw (IO.userError "Unexpected radix order")
  IO.println "All four binary-search-tree examples passed."
