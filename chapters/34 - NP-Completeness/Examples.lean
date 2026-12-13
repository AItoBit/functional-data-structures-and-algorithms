import NPCompleteness

open CLRS.NPCompleteness
open SubsetReduction

/-- info: 432 -/
#guard_msgs in
#eval pack [2,3,4]

/-- info: 4411 -/
#guard_msgs in
#eval encode (goalDigits (n:=2) (m:=2))
