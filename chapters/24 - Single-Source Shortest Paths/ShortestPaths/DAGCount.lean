import ShortestPaths.DAGChains
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.ShortestPaths.DAGChains

def countFrom (g : Adj n) : ℕ → Fin n → ℕ
  | 0, _ => 1
  | fuel+1, u => 1 + ((g u).map (countFrom g fuel)).sum

def pathsFrom (g : Adj n) : ℕ → Fin n → List (List (Fin n))
  | 0, u => [[u]]
  | fuel+1, u =>
    [u] :: (g u).flatMap (fun v => (pathsFrom g fuel v).map (u :: ·))

theorem count_enumerated (g : Adj n) (fuel : ℕ) (u : Fin n) :
    countFrom g fuel u = (pathsFrom g fuel u).length := by
  induction fuel generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [countFrom,pathsFrom,List.length_cons,List.length_flatMap]
    simp only [List.length_map]
    have eq : (g u).map (countFrom g k) = (g u).map (fun v => (pathsFrom g k v).length) :=
      List.map_congr_left (fun v _ => ih v)
    rw [eq]
    omega

theorem path_length_bound {g : Adj n} (fwd : ∀ u v, v ∈ g u → u < v)
    {u : Fin n} {p : List (Fin n)} (h : Chain g u p) :
    u.val + p.length < n := by
  induction h with
  | @stop u => simpa using u.isLt
  | @next u v vs edge tail ih =>
    change u.val + (v::vs).length < n
    have d : u.val < v.val := fwd _ _ edge
    simp only [List.length_cons]
    omega

theorem paths_head (g : Adj n) (fuel : ℕ) (u : Fin n) (p : List (Fin n))
    (h : p ∈ pathsFrom g fuel u) : p.head? = some u := by
  cases fuel with
  | zero =>
    simp [pathsFrom] at h
    subst p
    rfl
  | succ k =>
    rw [pathsFrom] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨v, _, m⟩ := List.mem_flatMap.mp h
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp m
      rfl

theorem path_generation (g : Adj n) (fuel : ℕ) (u : Fin n) (p : List (Fin n)) :
    u::p ∈ pathsFrom g fuel u ↔ Chain g u p ∧ p.length ≤ fuel := by
  induction fuel generalizing u p with
  | zero =>
    cases p with
    | nil => exact ⟨fun _ => ⟨.stop,by simp⟩,fun _ => by simp [pathsFrom]⟩
    | cons v p => simp [pathsFrom]
  | succ fuel ih =>
    cases p with
    | nil => simp [pathsFrom,Chain.stop]
    | cons v p =>
      constructor
      · intro h
        rw [pathsFrom] at h
        have m := (List.mem_cons.mp h).resolve_left (by simp)
        obtain ⟨z,zm,mm⟩ := List.mem_flatMap.mp m
        obtain ⟨q,qm,e⟩ := List.mem_map.mp mm
        have em : q = v::p := (List.cons.inj e).2
        subst q
        have ve : v = z := by simpa using paths_head g fuel z (v::p) qm
        subst z
        have b := (ih v p).mp qm
        exact ⟨.next zm b.1,Nat.succ_le_succ b.2⟩
      · rintro ⟨pchain,len⟩
        cases pchain with
        | next hz later =>
          rw [pathsFrom]
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.mpr ⟨v,hz,List.mem_map.mpr ⟨v::p,
            (ih v p).mpr ⟨later,Nat.le_of_succ_le_succ len⟩,rfl⟩⟩

theorem path_generation_all (g : Adj n)
    (fwd : ∀ u v, v ∈ g u → u < v) (u : Fin n) (p : List (Fin n)) :
    u::p ∈ pathsFrom g n u ↔ Chain g u p := by
  rw [path_generation]
  exact ⟨And.left,fun c => ⟨c,by have := path_length_bound fwd c; omega⟩⟩

def countTable (g : Adj n) : List (Fin n) → Vector ℕ n
  | [] => Vector.replicate n 0
  | u::us =>
    let tab := countTable g us
    tab.set u (1 + ((g u).map tab.get).sum) u.isLt

theorem nat_set (a : Vector ℕ n) (u v : Fin n) (d : ℕ) :
    (a.set u d u.isLt).get v = if v = u then d else a.get v := by
  simp only [Vector.get,Vector.getElem_set]
  by_cases h : v = u
  · simp [h]
  · have ne : u.val ≠ v.val := fun e => h (Fin.ext e.symm)
    simp [h,ne]

theorem count_stable (g : Adj n) (fwd : ∀ u v, v ∈ g u → u < v) (k l : ℕ) (u : Fin n)
    (hk : n - u.val ≤ k) (hl : n - u.val ≤ l) :
    countFrom g k u = countFrom g l u := by
  induction k generalizing l u with
  | zero => have i := u.isLt; omega
  | succ k ih =>
    cases l with
    | zero => have i := u.isLt; omega
    | succ l =>
      simp only [countFrom]
      rw [List.map_congr_left]
      intro v hv
      have uv : u.val < v.val := fwd _ _ hv
      exact ih l v (by omega) (by omega)

theorem table_count (g : Adj n) (fwd : ∀ u v, v ∈ g u → u < v)
    {order : List (Fin n)} (h : Ordered g order) :
    ∀ u ∈ order, (countTable g order).get u = countFrom g n u := by
  induction h with
  | empty => simp
  | @prepend u us fresh edge tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [countTable,nat_set]
      have pos := x.isLt
      cases n with
      | zero => omega
      | succ k =>
        simp only [countFrom]
        have maps : (g x).map (countTable g us).get = (g x).map (countFrom g k) := by
          apply List.map_congr_left
          intro v hv
          have vpos : x.val < v.val := fwd _ _ hv
          exact (ih v (edge v hv)).trans (count_stable _ fwd _ _ v (by omega) (by omega))
        rw [maps]
    · have ne : x ≠ u := fun eq => fresh (eq ▸ hx)
      simpa only [countTable,nat_set,if_neg ne] using ih x hx

/-- Count all nonempty-edge paths by summing the number from each start;
the one trivial path at each vertex is subtracted. -/
def totalPaths (g : Adj n) : ℕ :=
  let tab := countTable g (List.finRange n)
  ((List.finRange n).map fun u => tab.get u - 1).sum

theorem totalPaths_correct (g : Adj n) (fwd : ∀ u v, v ∈ g u → u < v) :
    totalPaths g = ((List.finRange n).map fun u => (pathsFrom g n u).length - 1).sum := by
  unfold totalPaths
  dsimp only
  rw [List.map_congr_left]
  intro u hu
  rw [table_count g fwd (all_ordered g fwd) _ hu,count_enumerated]

end CLRS.ShortestPaths.DAGChains
