import AllPairs.Johnson
import ShortestPaths.BellmanIndexed
import ShortestPaths.DijkstraIndexed

namespace CLRS.AllPairs.Johnson

open CLRS.ShortestPaths

abbrev AdjVector (n : ℕ) := Vector (List (Fin n × ℤ)) n

def prepend (h : Fin n → ℤ) (e : Arc n) (a : AdjVector n) : AdjVector n :=
  a.set e.src.val ((e.dst,e.weight+h e.src-h e.dst) :: a.get e.src) e.src.isLt

def reweightRows (es : List (Arc n)) (h : Fin n → ℤ) : AdjVector n :=
  es.foldr (prepend h) (Vector.replicate n [])

theorem reweightRows_ref (es : List (Arc n)) (h : Fin n → ℤ) :
    (reweightRows es h).get = reweightedAdj es h := by
  funext u
  induction es with
  | nil => simp [reweightRows,Vector.get,reweightedAdj]
  | cons a as ih =>
    change (prepend h a (reweightRows as h)).get u = _
    change (reweightRows as h)[u.val] = reweightedAdj as h u at ih
    by_cases eq : a.src = u
    · subst u
      simp [prepend,Vector.get,reweightedAdj,ih]
    · have ne : a.src.val ≠ u.val := fun e => eq (Fin.ext e)
      simp [prepend,Vector.get,reweightedAdj,ih,ne,eq]

abbrev MatrixVector (n : ℕ) := Vector (Vector (Option ℤ) n) n

def vectorMatrix (m : MatrixVector n) : Matrix n := fun u v => (m.get u).get v

/-- The super-source distance table and reweighted adjacency rows are
materialized once. Each output row runs Dijkstra once. -/
def vectorRun (es : List (Arc n)) : Option (MatrixVector n) :=
  let (p,ok) := Bellman.vectorRun (augment es) (Fin.last n)
  if ok then
    let h := Vector.ofFn fun v : Fin n => (p.get v.castSucc).getD 0
    let a := reweightRows es h.get
    some (Vector.ofFn fun u =>
      let row := Dijkstra.indexedDijkstra a.get u
      Vector.ofFn fun v => (row.get v).recTopCoe none
        (fun d => some (d+h.get v-h.get u)))
  else none

theorem vectorRun_ref (es : List (Arc n)) :
    (vectorRun es).map vectorMatrix = run es := by
  cases e : Bellman.vectorRun (augment es) (Fin.last n) with
  | mk ds b =>
    have p := Bellman.vectorRun_ref (augment es) (Fin.last n)
    rw [e] at p
    have ds_eq : ds.get = (Bellman.run (augment es) (Fin.last n)).1 :=
      congrArg Prod.fst p
    have b_eq : b = (Bellman.run (augment es) (Fin.last n)).2 :=
      congrArg Prod.snd p
    have h_eq : (Vector.ofFn fun v : Fin n => (ds.get v.castSucc).getD 0).get = potential es := by
      funext u
      rw [potential,← ds_eq]
      simp [Vector.get]
    have tabulate_get {α : Type} (f : Fin n → α) (v : Fin n) : (Vector.ofFn f).get v = f v := by
      simp [Vector.get]
    cases b with
    | false => simp [vectorRun,e,run,← b_eq]
    | true =>
      simp only [vectorRun,e,run,← b_eq,if_true,Option.map_some,Option.some.injEq,
        reweightRows_ref,h_eq,Dijkstra.indexedDijkstra_refines]
      change some (vectorMatrix _) = some _
      apply congrArg some
      funext u v
      simp only [vectorMatrix,tabulate_get, ← congrFun h_eq v, ← congrFun h_eq u,dijkstraOption]
      cases Dijkstra.dijkstra (reweightedAdj es (potential es)) u v using WithTop.recTopCoe <;> rfl

theorem vectorRun_correct (es : List (Arc n)) (d : MatrixVector n) (ok : vectorRun es = some d) :
    ∀ u v, Exact (edgeList es) u v ((d.get u).get v) := by
  have p := vectorRun_ref es
  rw [ok] at p
  exact run_correct es (vectorMatrix d) p.symm

theorem vectorRun_failure (es : List (Arc n)) : vectorRun es = none ↔ Negative es := by
  rw [← run_failure, ← vectorRun_ref es]
  cases vectorRun es <;> simp

end CLRS.AllPairs.Johnson
