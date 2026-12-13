import ShortestPaths.BellmanCycles

namespace CLRS.ShortestPaths.Bellman

def vectorInit (s : Fin n) : Vector (Option ℤ) n :=
  (Vector.replicate n none).set s.val (some 0) s.isLt

def vectorRelax (a : Vector (Option ℤ) n) (e : Arc n) : Vector (Option ℤ) n :=
  a.set e.dst.val (best (a.get e.dst) (extend (a.get e.src) e.weight)) e.dst.isLt

theorem vectorInit_ref (s : Fin n) : (vectorInit s).get = initial s := by
  funext v
  by_cases z : v = s
  · subst v; simp [vectorInit,initial,Vector.get]
  · have ne : s.val ≠ v.val := fun x => z (Fin.ext x.symm)
    simp [vectorInit,initial,Vector.get,ne,Ne.symm z]

theorem vectorRelax_ref (a : Vector (Option ℤ) n) (e : Arc n) :
    (vectorRelax a e).get = relax a.get e := by
  funext v
  by_cases eq : v = e.dst
  · subst v
    simp [vectorRelax,Vector.get,relax]
  · have ne : e.dst.val ≠ v.val := fun x => eq (Fin.ext x.symm)
    simp [vectorRelax,Vector.get,relax,ne,eq]

def vectorPass (es : List (Arc n)) (a : Vector (Option ℤ) n) :=
  es.foldl vectorRelax a

theorem vectorPass_ref (es : List (Arc n)) (a : Vector (Option ℤ) n) :
    (vectorPass es a).get = pass es a.get := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    change (vectorPass es (vectorRelax a e)).get = pass es (relax a.get e)
    rw [ih,vectorRelax_ref]

def vectorLabels (es : List (Arc n)) (s : Fin n) : ℕ → Vector (Option ℤ) n
  | 0 => vectorInit s
  | k+1 => vectorPass es (vectorLabels es s k)

theorem vectorLabels_ref (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    (vectorLabels es s k).get = labels es s k := by
  induction k with
  | zero => exact vectorInit_ref s
  | succ k ih => simp only [vectorLabels, labels, vectorPass_ref, ih]

def vectorRun (es : List (Arc n)) (s : Fin n) : Vector (Option ℤ) n × Bool :=
  let d := vectorLabels es s (n-1)
  (d, !(es.any (improves d.get)))

theorem vectorRun_ref (es : List (Arc n)) (s : Fin n) :
    ((vectorRun es s).1.get, (vectorRun es s).2) = run es s := by
  simp [vectorRun,run,vectorLabels_ref]

/-- Worst-case number of initialized cells, relaxation attempts and
final edge checks in the indexed-operations model. -/
def work (es : List (Arc n)) : ℕ := n + (n-1)*es.length + es.length

theorem work_eq (es : List (Arc n)) (s : Fin n) : work es = n + n*es.length := by
  have hn := s.isLt
  have hc : (n-1).succ = n := by omega
  unfold work
  rw [Nat.add_assoc, ← Nat.succ_mul, hc]

end CLRS.ShortestPaths.Bellman
