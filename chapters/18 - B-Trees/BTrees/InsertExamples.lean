import BTrees.InsertVariants

namespace CLRS.BTrees.Insertion

def exerciseSnapshots : List (List String) :=
  exerciseRun.1.map fun pages => pages.map fun keys => String.mk (keys.map Char.ofNat)

def exerciseFinal : List String :=
  (levels exerciseRun.2.2).map fun keys => String.mk (keys.map Char.ofNat)

theorem exercise_final :
    exerciseFinal = ["KQ","BF","A","CDE","H","M","L","NP","TW","RS","V","XYZ"] := by decide

theorem exercise_snapshots :
    exerciseSnapshots =
      [["FQS"], ["Q","CFK","S"], ["FQ","C","HKL","STV"], ["FQT","C","HKL","S","VW"],
       ["Q","FK","C","H","LMN","T","RS","VW"], ["Q","FKM","C","H","L","NP","T","RS","VW"],
       ["KQ","F","ABC","H","M","L","NP","T","RS","VWX"],
       ["KQ","F","ABC","H","M","L","NP","TW","RS","V","XY"]] := by decide

end CLRS.BTrees.Insertion
