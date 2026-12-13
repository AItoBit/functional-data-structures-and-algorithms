import BTrees.Bounds
import BTrees.Insert

namespace CLRS.BTrees.Insertion

open Bounds

/-- Drop key values but keep all key counts and child relationships. -/
def shape : {h : ℕ} → Page α h → Shape
  | 0, xs => .node xs.length []
  | _+1, (first,rest) => .node rest.length (shape first :: rest.map (shape ·.2))

private theorem tailKeys_length (f : Page α h → List α) (g : Page α h → Shape)
    (len : ∀ p, (f p).length = (g p).count) (xs : List (α × Page α h)) :
    (tailKeys f xs).length = xs.length + (xs.map (fun p => (g p.2).count)).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp [ih,len]
    omega

theorem inorder_length : ∀ {h : ℕ} (p : Page α h), (inorder p).length = (shape p).count := by
  intro h
  induction h with
  | zero => intro p; simp [inorder, shape, Shape.count]
  | succ h ih =>
    rintro ⟨first,rest⟩
    simp [inorder,shape,Shape.count,List.map_map,Function.comp_def,tailKeys_length _ _ ih,ih]
    omega

theorem page_height_bound (t : ℕ) (ht : 2 ≤ t) (p : Page α h)
    (valid : Shape.Valid t true h (shape p)) : h ≤ Nat.log t (((inorder p).length+1)/2) := by
  rw [inorder_length]
  exact Shape.height_bound t ht h (shape p) valid

theorem page_capacity_bound (t : ℕ) (ht : 1 ≤ t) (p : Page α h)
    (valid : Shape.Valid t true h (shape p)) : (inorder p).length+1 ≤ (2*t)^(h+1) := by
  rw [inorder_length]
  exact Shape.upper t ht h (shape p) true valid

def fiveA : Page ℕ 1 := Page.branch (Page.leaf [1]) [(2,Page.leaf [3,4,5])]
def fiveB : Page ℕ 1 := Page.branch (Page.leaf [1,2]) [(3,Page.leaf [4,5])]
def fiveC : Page ℕ 1 := Page.branch (Page.leaf [1,2,3]) [(4,Page.leaf [5])]
def fiveD : Page ℕ 1 := Page.branch (Page.leaf [1]) [(2,Page.leaf [3]),(4,Page.leaf [5])]

theorem five_witnesses :
    ∀ p ∈ [fiveA,fiveB,fiveC,fiveD],
      Shape.Valid 2 true 1 (shape p) ∧ inorder p = [1,2,3,4,5] := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp [fiveA,fiveB,fiveC,fiveD,shape,Page.branch,Page.leaf,Shape.Valid,inorder]

theorem five_shapes_of_labels (p : Page ℕ h) (valid : Shape.Valid 2 true h (shape p))
    (keys : inorder p = [1,2,3,4,5]) : h = 1 ∧ shape p ∈ [Shape.fiveA,Shape.fiveB,Shape.fiveC,Shape.fiveD] :=
  (Shape.five_shapes _ _).mp ⟨valid, by rw [← inorder_length,keys]; rfl⟩

end CLRS.BTrees.Insertion
