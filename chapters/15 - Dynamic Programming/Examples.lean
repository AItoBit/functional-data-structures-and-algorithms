import DynamicProgramming

open CLRS.DynamicProgramming

def main : IO Unit := do
  unless (Rod.solve Rod.samplePrice 7).revenue == 18 do
    throw (IO.userError "Unexpected rod-cutting value")
  unless MatrixChain.exercise.value == 2010 do
    throw (IO.userError "Unexpected matrix-chain cost")
  unless (LCS.solve "ABCBDAB".toList "BDCABA".toList).length == 4 do
    throw (IO.userError "Unexpected common subsequence length")
  unless Palindrome.solve "character".toList == "carac".toList do
    throw (IO.userError "Unexpected palindromic subsequence")
  unless (NeatPrinting.format #[3,2,2,5] 6).map (·.cost) == some 28 do
    throw (IO.userError "Unexpected line-breaking penalty")
  unless Party.party Party.company == ([1,4],12) do
    throw (IO.userError "Unexpected guest list")
  unless StringBreak.exercise.1 == 38 do
    throw (IO.userError "Unexpected least-cost string break")
  unless (Bitonic.solve (fun i j => j-i) (W:=Nat) 2).map Bitonic.Candidate.score == some 6 do
    throw (IO.userError "Unexpected bitonic tour cost")
  IO.println "All eight dynamic-programming examples passed."
