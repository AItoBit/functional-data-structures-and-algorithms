import StringMatching

open CLRS.StringMatching

def examplePattern := "0001".toList
def exampleText := "000010001010001".toList

/-- info: [4, 4, 3, 2, 1, 4, 3, 2, 1, 2, 1, 4] -/
#guard_msgs in
#eval (alignments examplePattern exampleText).map
  (fun s => (prefixCheck examplePattern (exampleText.drop s)).2)

/-- info: [1, 5, 11] -/
#guard_msgs in
#eval naive examplePattern exampleText

/-- info: [1, 5, 11] -/
#guard_msgs in
#eval RabinKarp.matchMod 10 11 Char.toNat examplePattern exampleText

/-- info: [1, 5, 11] -/
#guard_msgs in
#eval (KMP.search examplePattern exampleText).1

/-- info: [0, 2] -/
#guard_msgs in
#eval fastFiniteMatch (n:=2) [0,1,0] [0,1,0,1,0]

/-- info: [1, 4] -/
#guard_msgs in
#eval (distinctMatch "abc".toList "aabcabc".toList).1

example : Gap.occurs [.letter 'a', .letter 'b', .gap, .letter 'b', .letter 'a', .gap, .letter 'c']
    "cabccbacbacab".toList = true := by decide +kernel

example : Gap.occursDFA (σ:=3) [.letter 0,.letter 1,.gap,.letter 1,.letter 0,.gap,.letter 2]
    [2,0,1,2,2,1,0,2,1,0,2,0,1] = true := by decide +kernel

/-- info: ([0, 2], [1, 3]) -/
#guard_msgs in
#eval SharedAutomaton.matchBoth "aba".toList "ba".toList "ababa".toList

/-- info: [0, 2, 4] -/
#guard_msgs in
#eval Repetition.matcherLinearOutput "abab".toList "abababab".toList

/-- info: true -/
#guard_msgs in
#eval KMP.cyclicRotation "arc".toList "car".toList

/-- info: [1, 5, 11] -/
#guard_msgs in
#eval (KMP.searchShortcut examplePattern exampleText).1
