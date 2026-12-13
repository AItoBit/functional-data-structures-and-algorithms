import MaximumFlow
open CLRS.MaximumFlow

example : ((Edmonds.puckPaths 4 (fun _ _ => 0)).map Prod.snd).sum = 23 := by decide

example :
    (Push.relabelToFrontScan Push.Example.luckyPuck 0 5 1000 1000).map Push.Example.outValue =
      some 23 := Push.Example.luckyFront
