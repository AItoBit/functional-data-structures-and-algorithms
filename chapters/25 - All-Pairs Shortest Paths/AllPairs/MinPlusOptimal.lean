import AllPairs.MinPlusAlgorithms
import ShortestPaths.BellmanCycles

namespace CLRS.AllPairs.MinPlus

open CLRS.ShortestPaths CLRS.ShortestPaths.Bellman

def arcs (a : Matrix n) : List (Arc n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if a i j = ⊤ then none else some ⟨i,j,(a i j).untopD 0⟩

theorem arcs_exact (a : Matrix n) (e : Arc n) :
    e ∈ arcs a ↔ a e.src e.dst = (e.weight : Dist) := by
  obtain ⟨s,t,z⟩ := e
  constructor
  · intro h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,e⟩ := List.mem_filterMap.mp h
    by_cases q : a i j = ⊤
    · simp [q] at e
    · obtain ⟨w,he⟩ := WithTop.ne_top_iff_exists.mp q
      simp only [← he,WithTop.coe_ne_top,if_false,WithTop.untopD_coe,Option.some.injEq,Arc.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact he.symm
  · intro q
    apply List.mem_flatMap.mpr
    refine ⟨s,List.mem_finRange _,List.mem_filterMap.mpr ⟨t,List.mem_finRange _,?_⟩⟩
    change a s t = (z : Dist) at q
    simp [q,WithTop.untopD_coe]

theorem walk_to_arcs {a : Matrix n} {i j : Fin n} {w : ℤ} {k : ℕ}
    (h : MinPlus.Walk a k i j w) : Bellman.Walk (arcs a) i j w k := by
  induction h with
  | nil => exact .zero
  | @snoc k i j l x y p e ih =>
    exact .step (e:=⟨j,l,y⟩) ((arcs_exact _ _).mpr e) ih

theorem walk_from_arcs {a : Matrix n} {i j : Fin n} {w : ℤ} {k : ℕ}
    (h : Bellman.Walk (arcs a) i j w k) : MinPlus.Walk a k i j w := by
  induction h with
  | zero => exact .nil _
  | step mem h ih => exact .snoc ih ((arcs_exact _ _).mp mem)

def NoNegativeClosed (a : Matrix n) : Prop :=
  ∀ i w k, MinPlus.Walk a k i i w → 0 ≤ w

theorem shorten (a : Matrix n) (no : NoNegativeClosed a)
    {i j : Fin n} {k : ℕ} {w : ℤ} (walk : MinPlus.Walk a k i j w) :
    ∃ m ≤ n-1, ∃ d ≤ w, MinPlus.Walk a m i j d := by
  have none : Bellman.NoNegative (arcs a) i := by
    intro v _ d l h
    exact no v d l (walk_from_arcs h)
  obtain ⟨vs,p⟩ := (walk_to_arcs walk).trail
  obtain ⟨zs,d,q,nd,dc⟩ := p.shorten none ⟨0,0,.zero⟩
  have size := Bellman.simple_bound zs nd
  exact ⟨zs.length-1,by omega,d,dc,walk_from_arcs q.walk⟩

/-- At least n−1 edge slots suffice when diagonal padding is available
and no negative closed walk exists. -/
theorem unrestricted {a b : Matrix n} {k : ℕ} (h : Bounded a b k) (enough : n-1 ≤ k)
    (diag : ∀ i, a i i = 0) (none : NoNegativeClosed a) (i j : Fin n) (w : ℤ) :
    b i j ≤ (w : Dist) ↔ ∃ cost ≤ w, ∃ l, MinPlus.Walk a l i j cost := by
  rw [bounded_means_atMost diag h]
  constructor
  · rintro ⟨m,_,d,dw,p⟩
    exact ⟨d,dw,m,p⟩
  · rintro ⟨cost,cw,l,p⟩
    obtain ⟨m,small,d,dc,q⟩ := shorten a none p
    exact ⟨m,small.trans enough,d,dc.trans cw,q⟩

theorem fast_agrees (a : Indexed n) (diag : ∀ i, read a i i = 0)
    (none : NoNegativeClosed (read a)) :
    read (fast a) = read (slowIndexed a (n-1)) := by
  funext i j
  apply dist_ext
  intro w
  rw [slowIndexed_eq]
  rw [unrestricted (fast_bounded a) (Nat.le_pow_clog (by decide) _) diag none,
    unrestricted (slow_spec (read a) (n-1)) le_rfl diag none]

/-- Shortest-path predecessor from a final distance matrix, searching
for a last edge with the required equality. -/
def tightPredecessor (a distances : Matrix n) (s v : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun u =>
    decide (distances s v ≠ ⊤ ∧ distances s u + a u v = distances s v)

theorem tightPredecessor_spec (a distances : Matrix n) (s v u : Fin n)
    (h : tightPredecessor a distances s v = some u) :
    distances s v ≠ ⊤ ∧ distances s u + a u v = distances s v := by
  have q := List.find?_some (p:=fun x => decide (distances s v ≠ ⊤ ∧ distances s x + a x v = distances s v)) h
  exact of_decide_eq_true q

end CLRS.AllPairs.MinPlus
