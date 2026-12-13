import ShortestPaths.Karp

namespace CLRS.ShortestPaths.Karp
open Bellman Properties

theorem split_walk {es : List (Arc n)} {s t : Fin n} {c : ℤ} {p q : ℕ}
    (path : Walk es s t c (p+q)) :
    ∃ v a b, Walk es s v a p ∧ Walk es v t b q ∧ c = a+b := by
  induction q generalizing t c with
  | zero => exact ⟨t,c,0,path,.zero,by simp⟩
  | succ q ih =>
    cases path with
    | @step e z k em h =>
      obtain ⟨v,a,b,l,r,eq⟩ := ih h
      exact ⟨v,a,_,l,.step em r,by omega⟩

theorem repeat_zero_cycle {es : List (Arc n)} {s : Fin n} {l : ℕ}
    (cycle : Walk es s s 0 l) (copies : ℕ) :
    Walk es s s 0 (copies*l) := by
  induction copies with
  | zero => simpa using (Walk.zero (es:=es) (s:=s))
  | succ k ih => simpa [Nat.succ_mul] using ih.append cycle

theorem shortest_short {es : List (Arc n)} {s t : Fin n} {d : ℤ}
    (none : NoNegative es s) (h : Shortest es s t d) :
    ∃ k ≤ n-1, Walk es s t d k := by
  obtain ⟨k,path⟩ := h.1
  obtain ⟨vs,p⟩ := path.trail
  obtain ⟨zs,d',q,nd,dc⟩ := p.shorten none ⟨0,0,.zero⟩
  have b := h.2 _ _ q.walk
  have same := le_antisymm dc b
  have ln := simple_bound zs nd
  exact ⟨zs.length-1,by omega,same ▸ q.walk⟩

/-- After normalization to a nonnegative cycle-mean minimum, a reachable
zero cycle gives a vertex whose exact-n optimum already equals its global
shortest-path weight. Follow the zero cycle until the length reaches n. -/
theorem zero_cycle_hits_n {es : List (Arc n)} {s u : Fin n} {a : ℤ} {l : ℕ}
    (none : NoNegative es s) (source : Shortest es s u a)
    (cycle : Walk es u u 0 l) (nontrivial : 0 < l) :
    ∃ v c, Shortest es s v c ∧ Walk es s v c n := by
  obtain ⟨k,small,start⟩ := shortest_short none source
  have le : n ≤ n*l := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ l by omega)
  let r := n-k
  have rc : r ≤ n*l := by dsimp [r]; omega
  have split : r+(n*l-r)=n*l := Nat.add_sub_of_le rc
  have whole := repeat_zero_cycle cycle n
  rw [← split] at whole
  obtain ⟨v,b,c,out,back,eq⟩ := split_walk whole
  have w := start.append out
  have len : k+r = n := by dsimp [r]; omega
  rw [len] at w
  refine ⟨v,a+b,⟨⟨n,w⟩,?_⟩,w⟩
  intro d k p
  have h := source.2 _ _ (p.append back)
  omega

def ExactShortest (es : List (Arc n)) (s v : Fin n) (k : ℕ) (c : ℤ) : Prop :=
  Walk es s v c k ∧ ∀ w, Walk es s v w k → c ≤ w

theorem shortest_exists {es : List (Arc n)} {s t : Fin n} {d : ℤ} {k : ℕ}
    (none : NoNegative es s) (walk : Walk es s t d k) :
    ∃ c, Shortest es s t c := by
  obtain ⟨dist,unreachable⟩ := success_exact es s t ((success_iff _ _).mpr none)
  cases eq : (Bellman.run es s).1 t with
  | none => exact ((unreachable.mp eq) ⟨d,k,walk⟩).elim
  | some c => exact ⟨c,dist c eq⟩

/-- At every vertex with a finite exact-n label, one of the ratios in
Karp's expression has a nonnegative numerator. Its denominator is positive. -/
theorem max_nonnegative {es : List (Arc n)} {s v : Fin n} {x : ℤ}
    (none : NoNegative es s) (e : ExactShortest es s v n x) :
    ∃ k < n, ∃ y, ExactShortest es s v k y ∧ 0 ≤ x-y := by
  obtain ⟨y,h⟩ := shortest_exists none e.1
  obtain ⟨k,le,p⟩ := shortest_short none h
  have npos : 0 < n := Nat.zero_lt_of_lt s.isLt
  have lt : k < n := by omega
  exact ⟨k,lt,y,⟨p,fun w q => h.2 w k q⟩,by have := h.2 x n e.1; omega⟩

/-- Under the zero-mean normalization, one vertex has every defined ratio
nonpositive and at least one ratio equal to zero. -/
theorem minmax_zero_certificate {es : List (Arc n)} {s u : Fin n} {a : ℤ} {l : ℕ}
    (none : NoNegative es s) (source : Shortest es s u a)
    (cycle : Walk es u u 0 l) (nontrivial : 0 < l) :
    ∃ v x, ExactShortest es s v n x ∧
      (∀ k y, ExactShortest es s v k y → x-y ≤ 0) ∧
      ∃ k < n, ExactShortest es s v k x := by
  obtain ⟨v,x,best,long⟩ := zero_cycle_hits_n none source cycle nontrivial
  obtain ⟨k,le,short⟩ := shortest_short none best
  have pos := s.isLt
  exact ⟨v,x,⟨long,fun y h => best.2 y n h⟩,
    fun k y h => by have := best.2 y k h.1; omega,
    k,by omega,⟨short,fun y h => best.2 y k h⟩⟩

end CLRS.ShortestPaths.Karp
