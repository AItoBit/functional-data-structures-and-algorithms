import GraphAlgorithms.BFSIndexed
import GraphAlgorithms.BFSBipartite

namespace CLRS.GraphAlgorithms.BFS

inductive Color
  | white
  | gray
  | black
  deriving DecidableEq

def Color.isDiscovered : Color → Bool
  | .white => false
  | _ => true

/-- Finishing a vertex does not affect the only color predicate read by
an adjacency scan. This justifies retaining a single visited bit. -/
theorem finish_erases_same_bit :
    Color.gray.isDiscovered = Color.black.isDiscovered := rfl

theorem finish_does_not_change_guard (c : Fin n → Color) (u v : Fin n)
    (hu : c u = .gray) :
    (if v = u then Color.black else c v).isDiscovered = (c v).isDiscovered := by
  by_cases e : v = u
  · subst v
    simp [hu,Color.isDiscovered]
  · simp [e]

def AdjMatrix (n : ℕ) := Fin n → Fin n → Bool

def matrixAdj (a : AdjMatrix n) : Adj n :=
  fun i => (List.finRange n).filter (a i)

theorem matrixAdj_spec (a : AdjMatrix n) (i j : Fin n) :
    Edge (matrixAdj a) i j ↔ a i j = true := by
  simp [Edge,matrixAdj]

/-- Matrix traversal examines all n column entries for each expanded
vertex, including zero entries, and visits each such row once. -/
def matrixProbes (a : AdjMatrix n) (s : Fin n) : ℕ :=
  n * (indexedLayers (matrixAdj a) n (indexedBegin s)).flatten.length

theorem matrixProbes_bound (a : AdjMatrix n) (s : Fin n) :
    matrixProbes a s ≤ n * n := by
  have nd := indexedLayers_nodup (matrixAdj a) s 0 n
  exact Nat.mul_le_mul_left n (by simpa using nd.length_le_card)

/-- The quadratic bound is attained by the complete matrix. All vertices
are in the first two frontiers, including the source. -/
theorem matrixProbes_complete (s : Fin n) :
    matrixProbes (fun _ _ => true) s = n*n := by
  let a : AdjMatrix n := fun _ _ => true
  let g := matrixAdj a
  let xs := (indexedLayers g n (indexedStage g s 0)).flatten
  change n * xs.length = n*n
  have nd := indexedLayers_nodup g s 0 n
  have h (v : Fin n) : v ∈ xs := by
    have e : Edge g s v := (matrixAdj_spec a s v).mpr rfl
    have src : distance g s s = some 0 :=
      (distance_iff g s s 0).mpr ⟨.start,fun k h => (Nat.not_lt_zero k h).elim⟩
    obtain ⟨k,_,eh⟩ := edge_distance_bound g s s v 0 src e
    have hk : k < n := by
      obtain ⟨_,r,_⟩ := locate_sound v _ k eh
      have ht := (List.getElem?_eq_some_iff.mp r).choose
      simpa [frontiers] using ht
    have act := (active_iff g s v k).mpr ((distance_iff g s v k).mp eh)
    have mem := (indexedStage_refines g s k).2 v |>.mpr act
    exact (indexedLayers_mem g s v 0 n).mpr ⟨k,hk,by simpa using mem⟩
  have full : xs.toFinset = Finset.univ := by
    ext v
    simp [h v]
  have len : xs.length = n := by
    rw [← List.toFinset_card_of_nodup nd,full]
    simp
  rw [len]

/-- Indexed component labeling retains one vector of discovery bits
across all flood fills. Each nonempty layer receives its parity bit;
already processed components are skipped at the outer scan. -/
def paintRegion (g : Adj n) : ℕ → IndexedState n → Bits n → Bool → Bits n × Bits n
  | 0, t, colors, _ => (t.visited,colors)
  | fuel+1, t, colors, shade =>
    match t.pending with
    | [] => (t.visited,colors)
    | x::xs =>
      let colors := (x::xs).foldl (fun c y => c.set y.val shade y.isLt) colors
      paintRegion g fuel (t.next g) colors (!shade)

def paintComponents (g : Adj n) : Bits n → Bits n → List (Fin n) → Bits n
  | _, colors, [] => colors
  | seen, colors, x::xs =>
    if seen[x.val] then paintComponents g seen colors xs
    else
      let out := paintRegion g n ⟨Bits.mark seen x,[x]⟩ colors false
      paintComponents g out.1 out.2 xs

/-- Linear-scan implementation followed by an explicit certificate check.
The completeness proof in BFSBipartite is for the parity reference. -/
def indexedBipartite (g : Adj n) : Option (Bits n) :=
  let v := paintComponents g (Vector.replicate n false) (Vector.replicate n false) (List.finRange n)
  if checkColor g (fun x => v[x.val]) then some v else none

theorem indexedBipartite_valid (g : Adj n) (v : Bits n)
    (e : indexedBipartite g = some v) : Proper g (fun x => v[x.val]) := by
  unfold indexedBipartite at e
  dsimp only at e
  split at e
  · have eq := Option.some.inj e
    subst v
    exact (checkColor_iff _ _).mp ‹_›
  · contradiction

end CLRS.GraphAlgorithms.BFS
