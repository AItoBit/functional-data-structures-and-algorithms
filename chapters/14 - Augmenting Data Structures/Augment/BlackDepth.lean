import RedBlack.ExamplesProperties
import RedBlack.Rotations

namespace CLRS.Augment.BlackDepth
open CLRS.RedBlack

/-- CLRS black-height excludes the current node and includes a final NIL.
A NIL itself has black-height zero. -/
def blackHeight : CLRS.RedBlack.Tree α → ℕ
  | .empty => 0
  | .node _ l _ _ => blackHeight l + if color l = .black then 1 else 0

theorem blackHeight_exact {t : CLRS.RedBlack.Tree α} {k : ℕ} (h : Balanced t k) :
    blackHeight t = k + (if color t = .red then 1 else 0) := by
  induction h with
  | empty => rfl
  | red hl hr lc rc il ir =>
    rw [blackHeight, il, lc]
    rfl
  | black hl hr il ir =>
    rw [blackHeight, il]
    cases e : color _ <;> simp [e, color]

/-- Either child can supply the cached black-height of its parent. -/
theorem right_height_formula {l r : CLRS.RedBlack.Tree α} {x : α} {c : Color} {k : ℕ}
    (h : Balanced (.node c l x r) k) :
    blackHeight (.node c l x r) = blackHeight r + if color r = .black then 1 else 0 := by
  rw [blackHeight]
  cases h with
  | red hl hr lc rc => simp [blackHeight_exact hl, blackHeight_exact hr, lc, rc]
  | black hl hr =>
    rw [blackHeight_exact hl, blackHeight_exact hr]
    cases a : color l <;> cases b : color r <;> simp [a, b]

/-- Root recoloring leaves the root's own excluded black-height unchanged. -/
theorem recolor_root (c d : Color) (l r : CLRS.RedBlack.Tree α) (x : α) :
    blackHeight (.node c l x r) = blackHeight (.node d l x r) := rfl

def childContribution (c : Color) (stored : ℕ) :=
  stored + if c = .black then 1 else 0

/-- Left rotation preserves the old root's cached black-height. The new
root reads that cache and the old root color. -/
theorem left_cache_update (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    let old := blackHeight (.node c a x (.node d b y s))
    (old, childContribution c old) =
      (blackHeight (.node c a x b), blackHeight (.node d (.node c a x b) y s)) := rfl

/-- The promoted root keeps its old cache. The demoted root reads its new
left child's cache and color. -/
theorem right_cache_update (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    (childContribution (color b) (blackHeight b), blackHeight (.node d a x b)) =
      (blackHeight (.node c b y s), blackHeight (.node d a x (.node c b y s))) := rfl

/-- Inorder records carry the absolute depth at offset d. -/
def depthRecords : CLRS.RedBlack.Tree α → ℕ → List (α × ℕ)
  | .empty, _ => []
  | .node _ l x r, d => depthRecords l (d + 1) ++ (x,d) :: depthRecords r (d + 1)

theorem depth_keys (t : CLRS.RedBlack.Tree α) (d : ℕ) :
    (depthRecords t d).map Prod.fst = inorder t := by
  induction t generalizing d with
  | empty => rfl
  | node c l x r ihl ihr => simp [depthRecords, inorder, ihl, ihr]

theorem depth_shift (t : CLRS.RedBlack.Tree α) (d : ℕ) :
    depthRecords t (d+1) = (depthRecords t d).map (fun r => (r.1,r.2+1)) := by
  induction t generalizing d with
  | empty => rfl
  | node c l x r ihl ihr => simp [depthRecords, ihl, ihr]

def blocks (k : ℕ) : CLRS.RedBlack.Tree ℕ × ℕ × CLRS.RedBlack.Tree ℕ × ℕ × CLRS.RedBlack.Tree ℕ :=
  let t := allBlack () k
  let m := size t
  (label 0 t, m, label (m+1) t, m+m+1, label (m+m+2) t)

def initial (k : ℕ) : CLRS.RedBlack.Tree ℕ :=
  let (a,x,b,y,c) := blocks k
  .node .black a x (.node .red b y c)

def rotated (k : ℕ) : CLRS.RedBlack.Tree ℕ :=
  let (a,x,b,y,c) := blocks k
  .node .black (.node .red a x b) y c

theorem initial_balanced (k : ℕ) : Balanced (initial k) (k+1) := by
  unfold initial blocks
  apply Balanced.black
  · exact label_balanced (allBlack_balanced () k) _
  · apply Balanced.red
    · exact label_balanced (allBlack_balanced () k) _
    · exact label_balanced (allBlack_balanced () k) _
    · simp
    · simp

theorem rotated_balanced (k : ℕ) : Balanced (rotated k) (k+1) := by
  unfold rotated blocks
  apply Balanced.black
  · apply Balanced.red
    · exact label_balanced (allBlack_balanced () k) _
    · exact label_balanced (allBlack_balanced () k) _
    · simp
    · simp
  · exact label_balanced (allBlack_balanced () k) _

private theorem stitch (s n m : ℕ) :
    List.range' s n ++ (s+n) :: List.range' (s+n+1) m = List.range' s (n+m+1) := by
  change List.range' s n ++ List.range' (s+n) (m+1) = _
  rw [show n+m+1 = n+(m+1) by omega]
  exact List.range'_append_1

theorem initial_keys (k : ℕ) :
    inorder (initial k) = List.range' 0 (3*size (allBlack () k)+2) := by
  let m := size (allBlack () k)
  change inorder (.node .black (label 0 (allBlack () k)) m
    (.node .red (label (m+1) (allBlack () k)) (m+m+1) (label (m+m+2) (allBlack () k))))
    = List.range' 0 (3*m+2)
  simp only [inorder, label_inorder]
  change List.range' 0 m ++ m :: (List.range' (m+1) m ++ (m+m+1) ::
    List.range' (m+m+2) m) = _
  have mid : List.range' (m+1) m ++ (m+m+1) :: List.range' (m+m+2) m =
      List.range' (m+1) (m+m+1) := by
    have H := stitch (m+1) m m
    rw [show (m+1)+m = m+m+1 by omega, show m+m+1+1 = m+m+2 by omega] at H
    exact H
  rw [mid]
  have top := stitch 0 m (m+m+1)
  simp only [Nat.zero_add] at top
  rw [top]
  congr 1
  omega

theorem rotated_keys (k : ℕ) : inorder (rotated k) = inorder (initial k) := by
  simp [initial,rotated,blocks,inorder,List.append_assoc]

theorem depth_witness_valid (k : ℕ) : Valid (initial k) ∧ Valid (rotated k) := by
  have ord : (inorder (initial k)).Pairwise (· < ·) := by
    rw [initial_keys]
    exact List.pairwise_lt_range'
  exact ⟨⟨ord, rfl, k+1, initial_balanced k⟩,
    ⟨rotated_keys k ▸ ord, rfl, k+1, rotated_balanced k⟩⟩

/-- Left rotation with recoloring increases the depth of every key of the
leftmost complete block. This block has exactly one third of the internal
nodes after omitting the two rotation pivots. -/
theorem depth_linear_witness (k : ℕ) :
    ∃ a : CLRS.RedBlack.Tree ℕ, size (initial k) = 3*size a + 2 ∧ size a + 1 = 2^k ∧
      ∀ x ∈ inorder a, ∃ d, (x,d) ∈ depthRecords (initial k) 0 ∧
        (x,d+1) ∈ depthRecords (rotated k) 0 := by
  let a := label 0 (allBlack () k)
  refine ⟨a, ?_, by simp [a, allBlack_size], ?_⟩
  · simp [initial, blocks, a, size]
    omega
  · intro x hx
    rw [← depth_keys a 1] at hx
    obtain ⟨⟨y,d⟩, hm, eq⟩ := List.mem_map.mp hx
    change y = x at eq
    subst y
    refine ⟨d, ?_, ?_⟩
    · exact List.mem_append_left _ hm
    · have h' : (x,d+1) ∈ depthRecords a 2 := by
        rw [depth_shift]
        exact List.mem_map.mpr ⟨(x,d), hm, rfl⟩
      exact List.mem_append_left _ (List.mem_append_left _ h')

end CLRS.Augment.BlackDepth
