import GraphAlgorithms.BFSPaths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort

namespace CLRS.GraphAlgorithms.BFS

abbrev Bits (n : ℕ) := Vector Bool n

def Bits.mark (b : Bits n) (x : Fin n) : Bits n := b.set x.val true x.isLt

@[simp] theorem mark_get (b : Bits n) (x y : Fin n) :
    (Bits.mark b x)[y.val] = (if y = x then true else b[y.val]) := by
  by_cases e : y = x
  · subst y
    simp [Bits.mark]
  · have ne : y.val ≠ x.val := fun h => e (Fin.ext h)
    simp [Bits.mark,Vector.getElem_set,e,Ne.symm ne]

/-- Every occurrence makes one visited-bit test. A newly marked vertex is
emitted once, in first-discovery order. -/
def takeFresh : Bits n → List (Fin n) → Bits n × List (Fin n)
  | b, [] => (b,[])
  | b, x::xs =>
    if b[x.val] then takeFresh b xs
    else
      let tail := takeFresh (Bits.mark b x) xs
      (tail.1, x::tail.2)

theorem takeFresh_bits (b : Bits n) (xs : List (Fin n)) (v : Fin n) :
    (takeFresh b xs).1[v.val] = true ↔ b[v.val] = true ∨ v ∈ xs := by
  induction xs generalizing b with
  | nil => simp [takeFresh]
  | cons x xs ih =>
    by_cases bx : b[x.val] = true
    · by_cases e : v = x
      · subst v
        simp [takeFresh,bx,ih]
      · simp [takeFresh,bx,e,ih]
    · by_cases e : v = x
      · subst v
        simp [takeFresh,bx,ih]
      · simp [takeFresh,bx,e,ih]

theorem takeFresh_mem (b : Bits n) (xs : List (Fin n)) (v : Fin n) :
    v ∈ (takeFresh b xs).2 ↔ b[v.val] = false ∧ v ∈ xs := by
  induction xs generalizing b with
  | nil => simp [takeFresh]
  | cons x xs ih =>
    by_cases bx : b[x.val] = true
    · by_cases e : v = x
      · subst v
        simp [takeFresh,bx,ih]
      · simp [takeFresh,bx,e,ih]
    · have bf := Bool.eq_false_iff.mpr bx
      by_cases e : v = x
      · subst v
        simp [takeFresh,bx,bf]
      · simp [takeFresh,bx,e,ih]

theorem takeFresh_nodup (b : Bits n) (xs : List (Fin n)) :
    (takeFresh b xs).2.Nodup := by
  induction xs generalizing b with
  | nil => simp [takeFresh]
  | cons x xs ih =>
    by_cases bx : b[x.val] = true
    · simp [takeFresh,bx,ih]
    · simp [takeFresh,bx,ih,takeFresh_mem]

structure IndexedState (n : ℕ) where
  visited : Bits n
  pending : List (Fin n)

def indexedBegin (s : Fin n) : IndexedState n :=
  ⟨Bits.mark (Vector.replicate n false) s,[s]⟩

def IndexedState.next (g : Adj n) (t : IndexedState n) : IndexedState n :=
  let fresh := takeFresh t.visited (expand g t.pending)
  ⟨fresh.1,fresh.2⟩

def indexedStage (g : Adj n) (s : Fin n) : ℕ → IndexedState n
  | 0 => indexedBegin s
  | k+1 => (indexedStage g s k).next g

theorem indexedStage_refines (g : Adj n) (s : Fin n) (k : ℕ) :
    (∀ v, (indexedStage g s k).visited[v.val] = true ↔ v ∈ (stage g s k).seen) ∧
    (∀ v, v ∈ (indexedStage g s k).pending ↔ v ∈ (stage g s k).active) := by
  induction k with
  | zero =>
    simp [indexedStage,stage,begin,indexedBegin]
  | succ k ih =>
    obtain ⟨marks,pending⟩ := ih
    have candidates (v : Fin n) :
        v ∈ expand g (indexedStage g s k).pending ↔
          ∃ u ∈ (stage g s k).active, Edge g u v := by
      simp only [mem_expand,pending]
    constructor
    · intro v
      change (takeFresh _ _).1[v.val] = true ↔ v ∈ _ ++ _
      rw [takeFresh_bits,marks,candidates,List.mem_append,mem_nextLayer]
      by_cases h : v ∈ (stage g s k).seen <;> simp [h]
    · intro v
      change v ∈ (takeFresh _ _).2 ↔ v ∈ (stage g s k).nextLayer g
      simpa only [takeFresh_mem, Bool.eq_false_iff, Ne, marks v, candidates, mem_nextLayer] using
        (and_comm (a := v ∉ (stage g s k).seen)
          (b := ∃ u ∈ (stage g s k).active, Edge g u v))

/-- Layer record returned by the indexed implementation. -/
def indexedLayers (g : Adj n) : ℕ → IndexedState n → List (List (Fin n))
  | 0, _ => []
  | k+1, t => t.pending :: indexedLayers g k (t.next g)

def indexedDistance (g : Adj n) (s v : Fin n) : Option ℕ :=
  locate v (indexedLayers g n (indexedBegin s))

theorem indexedLocate_refines (g : Adj n) (s v : Fin n) (k fuel : ℕ) :
    locate v (indexedLayers g fuel (indexedStage g s k)) =
      locate v (layers g fuel (stage g s k)) := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    have e := (indexedStage_refines g s k).2 v
    change (if v ∈ (indexedStage g s k).pending then some 0 else
        (locate v (indexedLayers g fuel (indexedStage g s (k+1)))).map Nat.succ) =
          if v ∈ (stage g s k).active then some 0 else
        (locate v (layers g fuel (stage g s (k+1)))).map Nat.succ
    by_cases h : v ∈ (stage g s k).active
    · simp [h,e.mpr h]
    · have h' : v ∉ (indexedStage g s k).pending := fun hv => h (e.mp hv)
      simp [h,h',ih]

theorem indexedDistance_correct (g : Adj n) (s v : Fin n) :
    indexedDistance g s v = distance g s v :=
  indexedLocate_refines g s v 0 n

/-- Number of probes of adjacency entries, charging each injected vertex
an additional unit. Runtime of reading an indexed cell is assumed to be
constant, as in the array model in Chapter 22. -/
def probeWork (g : Adj n) : ℕ → IndexedState n → ℕ
  | 0, _ => 0
  | k+1, t => ((expand g t.pending).length + t.pending.length) + probeWork g k (t.next g)

theorem pending_nodup (g : Adj n) (s : Fin n) (k : ℕ) :
    (indexedStage g s k).pending.Nodup := by
  cases k with
  | zero => simp [indexedStage,indexedBegin]
  | succ k => exact takeFresh_nodup _ _

theorem pending_disjoint (g : Adj n) (s : Fin n) (i j : ℕ) (lt : i < j) :
    List.Disjoint (indexedStage g s i).pending (indexedStage g s j).pending := by
  intro v hi hj
  have a := (active_iff g s v i).mp ((indexedStage_refines g s i).2 v |>.mp hi)
  have b := (active_iff g s v j).mp ((indexedStage_refines g s j).2 v |>.mp hj)
  exact b.2 i lt a.1

theorem indexedLayers_mem (g : Adj n) (s v : Fin n) (k fuel : ℕ) :
    v ∈ (indexedLayers g fuel (indexedStage g s k)).flatten ↔
      ∃ j < fuel, v ∈ (indexedStage g s (k+j)).pending := by
  induction fuel generalizing k with
  | zero => simp [indexedLayers]
  | succ fuel ih =>
    change v ∈ (indexedStage g s k).pending ++
      (indexedLayers g fuel (indexedStage g s (k+1))).flatten ↔ _
    rw [List.mem_append,ih]
    constructor
    · rintro (h | ⟨j,hj,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨j+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1] using h⟩
    · rintro ⟨j,hj,h⟩
      cases j with
      | zero => exact .inl h
      | succ j => exact .inr ⟨j,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1] using h⟩

theorem indexedLayers_nodup (g : Adj n) (s : Fin n) (k fuel : ℕ) :
    (indexedLayers g fuel (indexedStage g s k)).flatten.Nodup := by
  induction fuel generalizing k with
  | zero => simp [indexedLayers]
  | succ fuel ih =>
    change ((indexedStage g s k).pending ++
      (indexedLayers g fuel (indexedStage g s (k+1))).flatten).Nodup
    refine List.nodup_append.mpr ⟨pending_nodup g s k,ih (k+1),?_⟩
    intro v h₁ h₂
    obtain ⟨j,_,mem⟩ := (indexedLayers_mem g s v (k+1) fuel).mp h₂
    exact pending_disjoint g s k (k+1+j) (by omega) h₁ mem

def adjacencyEntries (g : Adj n) : ℕ := ((List.finRange n).flatMap g).length

theorem degreeSum_eq (g : Adj n) (xs : List (Fin n)) :
    ((xs.map fun x => (g x).length + 1).sum) = (expand g xs).length + xs.length := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    simp [expand,List.length_flatMap] at ih
    simp [expand,List.length_flatMap]
    omega

theorem probeWork_flatten (g : Adj n) (fuel : ℕ) (t : IndexedState n) :
    probeWork g fuel t = (((indexedLayers g fuel t).flatten).map
      (fun x => (g x).length+1)).sum := by
  induction fuel generalizing t with
  | zero => rfl
  | succ fuel ih =>
    simp only [probeWork,indexedLayers,List.flatten_cons,List.map_append,List.sum_append]
    rw [degreeSum_eq,ih]

theorem probeWork_bound (g : Adj n) (s : Fin n) :
    probeWork g n (indexedBegin s) ≤ adjacencyEntries g + n := by
  rw [probeWork_flatten,degreeSum_eq]
  let xs := (indexedLayers g n (indexedStage g s 0)).flatten
  have nd : xs.Nodup := indexedLayers_nodup g s 0 n
  let full := List.finRange n
  have nd' : full.Nodup := List.nodup_finRange n
  have sub : List.Subperm xs full := by
    exact List.subperm_of_subset nd (fun v _ => List.mem_finRange v)
  have small : (expand g xs).length ≤ (expand g full).length := by
    obtain ⟨ys,perm,short⟩ := sub
    have p := perm.flatMap_right g
    have q := (short.flatMap g).length_le
    exact p.length_eq.symm.trans_le q
  change (expand g xs).length + xs.length ≤ (expand g full).length + n
  exact Nat.add_le_add small (by simpa using nd.length_le_card)

end CLRS.GraphAlgorithms.BFS
