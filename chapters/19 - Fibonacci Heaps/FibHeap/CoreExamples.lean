import FibHeap.CoreConsolidate
import Mathlib.Data.Finset.Card

namespace CLRS.FibHeap

theorem Heap.insert_valid [LinearOrder α] (h : Heap α) (i : ℕ) (k : α) (hv : h.Valid) :
    (h.insert i k).Valid := by
  apply meld_valid _ _ hv
  refine ⟨?_,?_⟩
  · simp [singletonTree,CachedMin,Roots.flatten]
  · intro p hp
    simp [singletonTree,roots,Roots.flatten] at hp
    subst p
    exact .node (by simp) (by simp)

theorem Heap.insert_keys [LinearOrder α] (h : Heap α) (i : ℕ) (k : α) :
    (h.insert i k).keys.Perm (k :: h.keys) := by
  unfold insert keys
  have hp := List.Perm.flatMap_right Tree.keys (meld_roots h (singletonTree (.node i k false [])))
  simp [singletonTree,roots,Roots.flatten,Tree.keys,Tree.forestKeys] at hp
  exact hp.trans (List.perm_append_comm (l₁ := h.roots.flatMap Tree.keys) (l₂ := [k]))

theorem Heap.extract_root_bound [LinearOrder α] (h out : Heap α) (z : Tree α) (D : ℕ)
    (ex : h.extractMin = some (z,out)) (bound : ∀ t ∈ out.roots, t.degree ≤ D) :
    out.roots.length ≤ D+1 := by
  let degrees := out.roots.map Tree.degree
  have nodup : degrees.Nodup := extract_root_degrees h out z ex
  have hsub : degrees.toFinset ⊆ Finset.range (D+1) := by
    intro k hk
    have hm : k ∈ degrees := List.mem_toFinset.mp hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound p hp))
  have card := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup nodup,Finset.card_range,List.length_map] at card

theorem Heap.extract_amortized_bound [LinearOrder α] (h out : Heap α) (z : Tree α)
    (work D : ℕ) (ex : h.extractWithWork = some (z,out,work))
    (before : z.degree ≤ D) (after : ∀ t ∈ out.roots, t.degree ≤ D) :
    work + 2*out.potential ≤ 2*h.potential + (5*D+2) := by
  have hx : h.extractMin = some (z,out) := by simp [extractMin,ex]
  have hw := extract_amortized h out z work D ex (extract_root_bound h out z D hx after)
  omega

namespace Figure19_4

private def node (k : ℕ) (children : List (Tree ℕ)) (marked := false) : Tree ℕ :=
  .node k k marked children

private def leaf (k : ℕ) : Tree ℕ := node k []

/-- Root and child order are immaterial to the heap properties. This
fixture lists the children of 7 in the order shown in Figure 19.4(m). -/
def exampleHeap : Heap ℕ :=
  some (node 7 [node 24 [node 26 [leaf 35],leaf 46],
    node 17 [leaf 30],leaf 23],
    .pair (.single (node 18 [node 21 [leaf 52],leaf 39]))
      (.single (node 38 [leaf 41])))

def next : Option (Tree ℕ × Heap ℕ) := exampleHeap.extractMin

def rootDegrees : List (ℕ × ℕ) :=
  match next with
  | none => []
  | some (_,h) => h.roots.map fun p => (p.key,p.degree)

theorem output : rootDegrees = [(17,2),(18,3),(23,0)] := by rfl

theorem next_minimum : (next.bind fun (_,h) => h.minimum.map Tree.key) = some 17 := by rfl

end Figure19_4
end CLRS.FibHeap
