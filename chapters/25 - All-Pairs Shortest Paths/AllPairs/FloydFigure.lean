import AllPairs.FloydInPlace
import Mathlib.Data.Fin.VecNotation

namespace CLRS.AllPairs.Floyd

/-- Figure 25.2. The book numbers vertices from 1 to 6. -/
def figure252 : Weights (Fin 6) := fun i j =>
  (![
    ![none, none, none, none, some (-1), none],
    ![some 1, none, none, some 2, none, none],
    ![none, some 2, none, none, none, some (-8)],
    ![some (-4), none, none, none, some 3, none],
    ![none, some 7, none, none, none, none],
    ![none, some 5, some 10, none, none, none]]) i j

def rows (d : Matrix n) : List (List (Option ℤ)) :=
  d.toArray.toList.map (fun v => v.toArray.toList)

/-- Initial matrix followed by all six pivot snapshots. -/
def figureStages : List (List (List (Option ℤ))) :=
  ((List.finRange 6).scanl (fun d k => indexedPivot k d) (tabulate (initial figure252))).map rows

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem figure_stages : figureStages =
  [
  [
    [some 0, none, none, none, some (-1), none],
    [some 1, some 0, none, some 2, none, none],
    [none, some 2, some 0, none, none, some (-8)],
    [some (-4), none, none, some 0, some 3, none],
    [none, some 7, none, none, some 0, none],
    [none, some 5, some 10, none, none, some 0]
  ],
  [
    [some 0, none, none, none, some (-1), none],
    [some 1, some 0, none, some 2, some 0, none],
    [none, some 2, some 0, none, none, some (-8)],
    [some (-4), none, none, some 0, some (-5), none],
    [none, some 7, none, none, some 0, none],
    [none, some 5, some 10, none, none, some 0]
  ],
  [
    [some 0, none, none, none, some (-1), none],
    [some 1, some 0, none, some 2, some 0, none],
    [some 3, some 2, some 0, some 4, some 2, some (-8)],
    [some (-4), none, none, some 0, some (-5), none],
    [some 8, some 7, none, some 9, some 0, none],
    [some 6, some 5, some 10, some 7, some 5, some 0]
  ],
  [
    [some 0, none, none, none, some (-1), none],
    [some 1, some 0, none, some 2, some 0, none],
    [some 3, some 2, some 0, some 4, some 2, some (-8)],
    [some (-4), none, none, some 0, some (-5), none],
    [some 8, some 7, none, some 9, some 0, none],
    [some 6, some 5, some 10, some 7, some 5, some 0]
  ],
  [
    [some 0, none, none, none, some (-1), none],
    [some (-2), some 0, none, some 2, some (-3), none],
    [some 0, some 2, some 0, some 4, some (-1), some (-8)],
    [some (-4), none, none, some 0, some (-5), none],
    [some 5, some 7, none, some 9, some 0, none],
    [some 3, some 5, some 10, some 7, some 2, some 0]
  ],
  [
    [some 0, some 6, none, some 8, some (-1), none],
    [some (-2), some 0, none, some 2, some (-3), none],
    [some 0, some 2, some 0, some 4, some (-1), some (-8)],
    [some (-4), some 2, none, some 0, some (-5), none],
    [some 5, some 7, none, some 9, some 0, none],
    [some 3, some 5, some 10, some 7, some 2, some 0]
  ],
  [
    [some 0, some 6, none, some 8, some (-1), none],
    [some (-2), some 0, none, some 2, some (-3), none],
    [some (-5), some (-3), some 0, some (-1), some (-6), some (-8)],
    [some (-4), some 2, none, some 0, some (-5), none],
    [some 5, some 7, none, some 9, some 0, none],
    [some 3, some 5, some 10, some 7, some 2, some 0]
  ]
  ] := by decide

end CLRS.AllPairs.Floyd
