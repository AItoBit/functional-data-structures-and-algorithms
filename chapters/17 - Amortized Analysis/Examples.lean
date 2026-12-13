import Amortized

open CLRS.Amortized

def main : IO Unit := do
  let (bits, flips) := Counter.inc [true, true, false, false]
  IO.println s!"Increment 3: bits {bits}, flips {flips}"
  let (indices, work) := BitReverse.indices 4
  IO.println s!"Four-bit reversal: {indices}, charged work {work}"
