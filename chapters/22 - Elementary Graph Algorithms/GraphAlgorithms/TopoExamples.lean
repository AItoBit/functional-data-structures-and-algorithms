import GraphAlgorithms.SCCCondensation

namespace CLRS.GraphAlgorithms
namespace Topo

/-- Figure 22.8, indexed alphabetically from m through z. -/
def figure228 (x : Fin 14) : List (Fin 14) :=
  (#v[[4,5,11], [2,4,8], [5,6,9], [2,6,13], [7],
       [8,12], [5], [], [7], [10,11], [13], [], [9], []] :
      Vector (List (Fin 14)) 14)[x.val]

def fig228order := (byFinish figure228 (List.finRange 14)).map Fin.val

/-- Figure 22.6, indexed alphabetically from q through z. -/
def figure226 (x : Fin 10) : List (Fin 10) :=
  (#v[[2,3,6],[4,8],[5],[7,8],[8],[6],[2],[9],[0],[7]] :
      Vector (List (Fin 10)) 10)[x.val]

def fig226components := (SCC.kosaraju figure226 (List.finRange 10)).map (List.map Fin.val)

def fig226finish := (List.finRange 10).map fun x => (DFS.run figure226 (List.finRange 10)).finish x

def cyclic (x : Fin 3) : List (Fin 3) :=
  (#v[[1],[0,2],[0]] : Vector (List (Fin 3)) 3)[x.val]

def disagreements (adj : Fin n → List (Fin n)) (order : List (Fin n)) : ℕ :=
  (order.flatMap fun a => (adj a).filter fun b => decide (order.idxOf b ≤ order.idxOf a)).length

theorem dfs_does_not_minimize_bad_edges :
    disagreements cyclic [1,2,0] <
      disagreements cyclic (byFinish cyclic (List.finRange 3)) := by
  simp [disagreements,cyclic,byFinish,DFS.run,DFS.State.finished,DFS.forest,
    DFS.search,DFS.scan,List.finRange_succ,event_cons,event_node,event_nil]

def bacon (x : Fin 3) : List (Fin 3) :=
  (#v[[1,2],[0],[]] : Vector (List (Fin 3)) 3)[x.val]

def baconSCC :=
  (DFS.forest bacon (byFinish bacon (List.finRange 3)).reverse).map DFS.Tree.preorder

theorem ascending_original_fails :
    baconSCC = [[1,0,2]] ∧ SCC.kosaraju bacon (List.finRange 3) = [[0,1],[2]] := by
  have eq : revPost ([.node 0 [.node 1 [],.node 2 []]] : DFS.Forest (Fin 3)) = [0,2,1] := by
    simp [revPost_cons]
  simp [baconSCC,bacon,SCC.kosaraju,SCC.transposeAdj,eq,byFinish,DFS.run,
    DFS.State.finished,DFS.forest,DFS.search,DFS.scan,List.finRange_succ,
    event_cons,event_node,event_nil]

#eval fig228order
#eval fig226components
#eval fig226finish

end Topo
end CLRS.GraphAlgorithms
