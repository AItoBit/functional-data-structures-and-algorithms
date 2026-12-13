import NumberTheoryAlgorithms

open CLRS.NumberTheoryAlgorithms

/-- info: 29 -/
#guard_msgs in
#eval euclid 899 493

/-- info: [11, 61] -/
#guard_msgs in
#eval congruenceSolutions 14 100 54

/-- info: 55 -/
#guard_msgs in
#eval (Fibonacci.squares Fibonacci.step 10) 1 0

/-- info: 42 -/
#guard_msgs in
#eval modPow (61*53) (modPow (61*53) 42 17) (rsaPrivateExponent 61 53 17)

/-- info: [83, 97] -/
#guard_msgs in
#eval trialFactors 8051

/-- info: false -/
#guard_msgs in
#eval millerRabin 561 [2,3,5]

/-- info: some 5 -/
#guard_msgs in
#eval pollardRho 15 20 2
