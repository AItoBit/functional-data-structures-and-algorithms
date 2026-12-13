import AllPairs.FloydPred

namespace CLRS.AllPairs.Floyd

abbrev PredMatrix (n : ℕ) := Vector (Vector (Option (Fin n)) n) n

def viewPred (m : PredMatrix n) : Pred (Fin n) := fun i j => (m.get i).get j

def tabulatePred (p : Pred (Fin n)) : PredMatrix n :=
  Vector.ofFn fun i => Vector.ofFn (p i)

@[simp] theorem view_tabulatePred (p : Pred (Fin n)) (i j : Fin n) :
    viewPred (tabulatePred p) i j = p i j := by simp [viewPred,tabulatePred,Vector.get]

def indexedPredPivot (k : Fin n) (state : Matrix n × PredMatrix n) : Matrix n × PredMatrix n :=
  (indexedPivot k state.1,tabulatePred (predPivot k (view state.1) (viewPred state.2)))

/-- The distance and predecessor matrices are updated together with strict
replacement. The previous pair of matrices is used throughout one sweep. -/
def indexedPred (w : Weights (Fin n)) (ps : List (Fin n)) : Matrix n × PredMatrix n :=
  ps.foldr indexedPredPivot (tabulate (initial w),tabulatePred (predInitial w))

theorem indexedPred_distance (w : Weights (Fin n)) (ps : List (Fin n)) :
    (indexedPred w ps).1 = indexed w ps := by
  induction ps with
  | nil => rfl
  | cons k ks ih =>
    change indexedPivot k (indexedPred w ks).1 = indexedPivot k (indexed w ks)
    rw [ih]

theorem indexedPred_agrees (w : Weights (Fin n)) (ps : List (Fin n)) (i j : Fin n) :
    viewPred (indexedPred w ps).2 i j = predRecurrence w ps i j := by
  induction ps generalizing i j with
  | nil => simp [indexedPred,predRecurrence]
  | cons k ks ih =>
    change viewPred (tabulatePred (predPivot k (view (indexedPred w ks).1)
      (viewPred (indexedPred w ks).2))) i j = predPivot k (recurrence w ks) (predRecurrence w ks) i j
    rw [view_tabulatePred,indexedPred_distance]
    simp [predPivot,changed,ih,indexed_agrees]

def runPred (w : Weights (Fin n)) : Matrix n × PredMatrix n :=
  indexedPred w (List.finRange n).reverse

theorem runPred_shortest_tree (w : Weights (Fin n)) (ok : NoNegativeClosed w)
    (i j : Fin n) (d : ℤ) (h : view (runPred w).1 i j = some d) :
    PredWalk w (viewPred (runPred w).2 i) i j d := by
  have erasure : view (runPred w).1 i j = view (run w) i j := by
    simp [runPred,indexedPred_distance,run]
  have eq : viewPred (runPred w).2 i = predRecurrence w (List.finRange n).reverse i := by
    funext j
    exact indexedPred_agrees w _ i j
  rw [eq]
  exact final_predecessors_tree w ok i j d (erasure ▸ h)

end CLRS.AllPairs.Floyd
