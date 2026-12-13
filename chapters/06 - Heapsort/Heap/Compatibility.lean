import Heap.Geometry
import Heap.Build
import Heap.Queue

/-! # Equivalent presentations of the active heap prefix -/
namespace CLRS.Heap

theorem child_heap_iff {α : Type*} [LinearOrder α] (A : ℕ → α) (n : ℕ) :
    Build.HeapFrom A n 1 ↔ Geometry.MaxHeap A n := by
  constructor
  · intro hb i hi hin
    have hp : 1 ≤ Geometry.parent i := by unfold Geometry.parent; omega
    exact hb (Geometry.parent i) hp hp (by unfold Geometry.parent; omega) i
      (Geometry.parent_cases (i:=i)) hin
  · intro hb i _ hi _ c h hc
    rcases h with rfl | rfl
    · have e := hb (2*i) (by omega) hc
      change A (Geometry.left i) ≤ A (Geometry.parent (Geometry.left i)) at e
      rwa [Geometry.parent_left] at e
    · have e := hb (2*i+1) (by omega) hc
      change A (Geometry.right i) ≤ A (Geometry.parent (Geometry.right i)) at e
      rwa [Geometry.parent_right] at e

theorem queue_heap_iff {α : Type*} [LinearOrder α] (A : ℕ → α) (n : ℕ) :
    Queue.IsHeap A n ↔ Geometry.MaxHeap A n := by
  constructor
  · intro h i hi hn
    exact h i hi hn (by omega)
  · intro h i hi hn _
    exact h i hi hn

end CLRS.Heap
