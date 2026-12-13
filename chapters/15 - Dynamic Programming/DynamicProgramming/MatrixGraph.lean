import DynamicProgramming.MatrixWork
import Mathlib.Data.Fintype.BigOperators

namespace CLRS.DynamicProgramming.MatrixChain

open scoped BigOperators
open Finset

/-- Row is chain length minus one; each row lists exactly its legal starts. -/
abbrev Vertex (n : ℕ) := Σ w : Fin n, Fin (n - w)

abbrev Arc (n : ℕ) := Σ v : Vertex n, Fin v.1 × Bool

def vertex (v : Vertex n) : ℕ × ℕ := (v.2,v.1+1)

def endpoints (a : Arc n) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let v := a.1
  let k := a.2.1.val+1
  if a.2.2 then (vertex v, (v.2+k,v.1+1-k)) else (vertex v, (v.2,k))

theorem vertex_injective (n : ℕ) : Function.Injective (@vertex n) := by
  intro u v e
  have eqw := congrArg Prod.snd e
  have eqi := congrArg Prod.fst e
  obtain ⟨w,i⟩ := u
  obtain ⟨v,j⟩ := v
  have h : w = v := Fin.ext (by simp [vertex] at eqw; omega)
  subst v
  exact congrArg (Sigma.mk w) (Fin.ext eqi)

theorem vertex_complete (n i w : ℕ) (h : 0 < w) (e : i+w ≤ n) :
    ∃ v : Vertex n, vertex v = (i,w) := by
  let r : Fin n := ⟨w-1,by omega⟩
  let c : Fin (n-r) := ⟨i,by dsimp [r]; omega⟩
  exact ⟨⟨r,c⟩, by simp [vertex, r,c, Nat.sub_add_cancel (by omega : 1 ≤ w)]⟩

theorem endpoints_injective (n : ℕ) : Function.Injective (@endpoints n) := by
  intro a b eq
  obtain ⟨v,k,c⟩ := a
  obtain ⟨u,j,d⟩ := b
  have vv : v = u := vertex_injective n (by
    have e := congrArg Prod.fst eq
    cases c <;> cases d <;> simpa [endpoints] using e)
  subst u
  cases c <;> cases d <;> simp [endpoints] at eq ⊢
  all_goals omega

theorem endpoints_edge (a : Arc n) : Edge n (endpoints a).1 (endpoints a).2 := by
  obtain ⟨⟨w,i⟩,k,d⟩ := a
  have h : i.val + (w.val+1) ≤ n := by have := i.isLt; omega
  have q : k.val+1 < w.val+1 := by
    have e := k.isLt
    change k.val < w.val at e
    exact Nat.succ_lt_succ e
  cases d
  · exact .left (by omega) q h
  · exact .right (by omega) q h

theorem edge_indexed {x y : ℕ × ℕ} (e : Edge n x y) :
    ∃ a : Arc n, endpoints a = (x,y) := by
  cases e with
  | @left i k w hk hw hi =>
    let width : Fin n := ⟨w-1,by omega⟩
    let start : Fin (n-width) := ⟨i,by dsimp [width]; omega⟩
    let split : Fin width := ⟨k-1,by dsimp [width]; omega⟩
    refine ⟨⟨⟨width,start⟩,split,false⟩,?_⟩
    simp [endpoints, vertex, width, start, split]
    omega
  | @right i k w hk hw hi =>
    let width : Fin n := ⟨w-1,by omega⟩
    let start : Fin (n-width) := ⟨i,by dsimp [width]; omega⟩
    let split : Fin width := ⟨k-1,by dsimp [width]; omega⟩
    refine ⟨⟨⟨width,start⟩,split,true⟩,?_⟩
    simp [endpoints, vertex, width, start, split]
    omega

theorem vertices_count (n : ℕ) : Fintype.card (Vertex n) = slots n := by
  rw [Fintype.card_sigma,slots,sum_range]
  simp

theorem edges_count (n : ℕ) : Fintype.card (Arc n) = references n := by
  rw [Fintype.card_sigma, references, cutsChecked, sum_range, mul_sum]
  simp [Fintype.card_prod, Fintype.sum_sigma, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem subproblem_graph_counts (n : ℕ) :
    2 * Fintype.card (Vertex n) = n*(n+1) ∧
    Fintype.card (Arc n) = (n^3-n)/3 := by
  rw [vertices_count,edges_count]
  exact ⟨slots_exact n, reference_count n⟩

end CLRS.DynamicProgramming.MatrixChain
