import RedBlack

open CLRS.RedBlack

def main : IO Unit := do
  let t := Insertion.build ([41,38,31,12,19,8] : List Nat)
  unless inorder t == [8,12,19,31,38,41] do
    throw (IO.userError "Unexpected red-black insertion output")
  unless inorder (Delete.erase 31 t) == [8,12,19,38,41] do
    throw (IO.userError "Unexpected red-black deletion output")
  unless inorder (Join.join (Insertion.build [1,2,3]) 1 4 (Insertion.build [5]) 1) == [1,2,3,4,5] do
    throw (IO.userError "Unexpected red-black join output")
  unless AVL.doubleResult.rotations == 2 do
    throw (IO.userError "Unexpected AVL rotation count")
  IO.println "All four red-black tree examples passed."
