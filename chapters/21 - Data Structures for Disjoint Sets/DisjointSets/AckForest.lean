import DisjointSets.AckPath
import DisjointSets.Forest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic

namespace CLRS.DisjointSets.Ackermann

open Forest
open scoped BigOperators

def nodePotential (a : ℕ) (s : State n) (x : Fin n) : ℕ :=
  potential a (s.rank x) (s.rank (s.parent x))

def forestPotential (a : ℕ) (s : State n) : ℕ :=
  ∑ x, nodePotential a s x

def edge (s : State n) (x : Fin n) : Edge :=
  (s.rank x,s.rank (s.parent x))

theorem walk_rank_mem {s : State n} {x r : Fin n} {path : List (Fin n)}
    (walk : Walk s.parent x r path) (v : s.Valid) (y : Fin n) (hy : y ∈ path) :
    s.rank x ≤ s.rank y := by
  induction walk with
  | root => simp at hy
  | @step x r path ne walk ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    · exact (v.2 x ne).le.trans (ih hy)

theorem walk_nodup {s : State n} {x r : Fin n} {path : List (Fin n)}
    (h : Walk s.parent x r path) (v : s.Valid) : path.Nodup := by
  induction h with
  | root => simp
  | @step x r path ne walk ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro hm
    exact Nat.not_le_of_lt (v.2 x ne) (walk_rank_mem walk v _ hm)

theorem walk_edges {s : State n} {x r : Fin n} {path : List (Fin n)}
    (h : Walk s.parent x r path) (v : s.Valid) : ValidPath (s.rank r) (path.map (edge s)) := by
  induction h with
  | root => simp [ValidPath]
  | @step x r path ne walk ih =>
    constructor
    · intro e he
      simp only [List.map_cons,List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨v.2 x ne,(walk.rank_le v |> fun q => (Nat.le_add_right _ _).trans q)⟩
      · exact ih.1 _ he
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih.2⟩
      intro e he
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
      exact walk_rank_mem walk v _ hy

theorem sum_path {β : Type} [DecidableEq β] (path : List β) (hn : path.Nodup) (f : β → ℕ) :
    ∑ x ∈ path.toFinset, f x = (path.map f).sum := by
  induction path with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have hnmem : x ∉ xs.toFinset := by simpa using hx
    rw [List.toFinset_cons,Finset.sum_insert hnmem,ih hs,List.map_cons,List.sum_cons]

theorem compress_potential {a : ℕ} {s : State n} {x r : Fin n} {path : List (Fin n)}
    (h : Walk s.parent x r path) (v : s.Valid) :
    forestPotential a s = forestPotential a (compress s r path) +
      charge a (s.rank r) (path.map (edge s)) := by
  let f := fun y : Fin n => potential a (s.rank y) (s.rank (s.parent y)) -
      potential a (s.rank y) (s.rank r)
  have fsum : (∑ y ∈ path.toFinset, f y) = charge a (s.rank r) (path.map (edge s)) := by
    rw [sum_path path (walk_nodup h v)]
    simp [f, charge, edge, List.map_map, Function.comp_def]
  rw [← fsum]
  unfold forestPotential
  have hide : (∑ y ∈ path.toFinset, f y) =
      ∑ y : Fin n, if y ∈ path.toFinset then f y else 0 := by
    rw [← Finset.sum_filter]
    congr
    ext y
    simp
  rw [hide, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ path
  · have ne := h.member_not_root hy
    obtain ⟨ys,wy⟩ := h.member hy
    have le : s.rank (s.parent y) ≤ s.rank r := by
      cases wy with
      | root eq => exact (ne eq).elim
      | step _ tail =>
        exact (Nat.le_add_right _ _).trans (tail.rank_le v)
    have m := potential_mono (a:=a) (v.2 y ne).le le
    simp only [nodePotential,compress,if_pos hy,List.mem_toFinset, f]
    omega
  · simp [nodePotential,compress,hy]

/-- End-to-end find-set charge for the actual executable forest update.
The path cost counts one unit per visited node (including its update). -/
theorem forest_find {a : ℕ} {s t : State n} {x r : Fin n} {c : ℕ}
    (vs : s.Valid) (bound : ∀ y, s.rank y < A a 1) (run : s.find x = some (t,r,c)) :
    c + forestPotential a t ≤ forestPotential a s + (a+2) := by
  cases h : follow s.parent (s.cap+1) x with
  | none => simp [State.find,h] at run
  | some out =>
    obtain ⟨root,path⟩ := out
    simp [State.find,h] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    have w := follow_sound h
    have h₀ := compress_potential (a:=a) w vs
    have h₁ := find_charge (path.map (edge s)) (bound root) (walk_edges w vs)
    simp only [List.length_map] at h₁
    omega

theorem link_node {a : ℕ} {s : State n} {x y : Fin n} {b : Bool}
    (v : s.Valid) (hx : s.parent x = x) (hy : s.parent y = y) (ne : x ≠ y)
    (w : Fin n) :
    nodePotential a (linkTo s x y b) w ≤ nodePotential a s w + (if w = y then a else 0) := by
  by_cases wy : w = y
  · subst w
    cases b <;> simp [nodePotential,linkTo,hy,Ne.symm ne,potential_root,Nat.mul_add]
  · by_cases wx : w = x
    · subst w
      have bound (z : ℕ) : potential a (s.rank x) z ≤ a*s.rank x := by
        unfold potential
        split <;> omega
      simpa [nodePotential,linkTo,wy,hx,potential_root] using
        bound ((linkTo s x y b).rank y)
    · have rankMono : s.rank (s.parent w) ≤ (linkTo s x y b).rank (s.parent w) :=
        by simp [linkTo]
      have h : s.rank w ≤ s.rank (s.parent w) := by
        by_cases root : s.parent w = w
        · rw [root]
        · exact (v.2 w root).le
      have ps : (linkTo s x y b).parent w = s.parent w := by simp [linkTo,wx]
      have rs : (linkTo s x y b).rank w = s.rank w := by simp [linkTo,wy]
      simp only [nodePotential,ps,rs,if_neg wy,Nat.add_zero]
      exact potential_mono h rankMono

theorem forest_linkTo {a : ℕ} {s : State n} {x y : Fin n} {b : Bool}
    (v : s.Valid) (hx : s.parent x = x) (hy : s.parent y = y) (ne : x ≠ y) :
    forestPotential a (linkTo s x y b) ≤ forestPotential a s + a := by
  unfold forestPotential
  calc
    _ ≤ ∑ w : Fin n, (nodePotential a s w + (if w = y then a else 0)) :=
      Finset.sum_le_sum (fun w _ => link_node v hx hy ne w)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem forest_link {a : ℕ} {s : State n} {x y : Fin n}
    (v : s.Valid) (hx : s.parent x = x) (hy : s.parent y = y) :
    1 + forestPotential a (s.link x y) ≤ forestPotential a s + (a+1) := by
  unfold State.link
  by_cases e : x = y
  · rw [if_pos e]
    omega
  · rw [if_neg e]
    by_cases rk : s.rank y < s.rank x
    · rw [if_pos rk]
      have h := forest_linkTo (a:=a) (b:=false) v hy hx (Ne.symm e)
      omega
    · rw [if_neg rk]
      have h := forest_linkTo (a:=a) (b:=s.rank x == s.rank y) v hx hy e
      omega

theorem forest_make (a n : ℕ) : forestPotential a (make n) = 0 := by
  simp [forestPotential,nodePotential,make,potential_zero]

end CLRS.DisjointSets.Ackermann
