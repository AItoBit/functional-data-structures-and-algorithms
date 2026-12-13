import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! The exchange and contraction lemmas for Huffman coding. Leaves are
weighted occurrences, so equal-frequency characters may be distinguished
by their positions in the leaf list. -/
namespace CLRS.Greedy.Huffman

inductive Tree where
  | leaf (weight : ℕ)
  | fork (left right : Tree)
  deriving Repr, DecidableEq

def leaves : Tree → List ℕ
  | .leaf w => [w]
  | .fork l r => leaves l ++ leaves r

def weight : Tree → ℕ
  | .leaf w => w
  | .fork l r => weight l + weight r

def height : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => max (height l) (height r) + 1

/-- Charging the weight of each newly joined child increases its leaves'
depth by one. -/
def cost : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => cost l + cost r + weight l + weight r

theorem weight_sum (t : Tree) : weight t = (leaves t).sum := by
  induction t with
  | leaf w => simp [weight, leaves]
  | fork l r il ir => simp [weight, leaves, il, ir, List.sum_append]

theorem leaves_nonempty (t : Tree) : leaves t ≠ [] := by
  induction t with
  | leaf w => simp [leaves]
  | fork l r il ir => simp [leaves, il]

theorem height_positive {t : Tree} (h : 2 ≤ (leaves t).length) : 0 < height t := by
  cases t with
  | leaf w => simp [leaves] at h
  | fork l r => simp [height]

inductive Context where
  | hole
  | left (inner : Context) (right : Tree)
  | right (left : Tree) (inner : Context)

def plug : Context → Tree → Tree
  | .hole, t => t
  | .left c r, t => .fork (plug c t) r
  | .right l c, t => .fork l (plug c t)

def depth : Context → ℕ
  | .hole => 0
  | .left c _ | .right _ c => depth c + 1

def outside : Context → List ℕ
  | .hole => []
  | .left c r => outside c ++ leaves r
  | .right l c => leaves l ++ outside c

def outerHeight : Context → ℕ
  | .hole => 0
  | .left c r => max (outerHeight c) (height r) + 1
  | .right l c => max (height l) (outerHeight c) + 1

theorem plug_leaves (c : Context) (t : Tree) :
    (leaves (plug c t)).Perm (leaves t ++ outside c) := by
  induction c with
  | hole => simp [plug, outside]
  | left c r ih => simpa [plug, leaves, outside, List.append_assoc] using ih.append_right (leaves r)
  | right l c ih =>
    apply ((ih.append_left (leaves l)).trans _)
    change (leaves l ++ (leaves t ++ outside c)).Perm (leaves t ++ (leaves l ++ outside c))
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := leaves l) (l₂ := leaves t)).append_right (outside c)

theorem plug_weight (c : Context) (t : Tree) :
    weight (plug c t) = weight t + (outside c).sum := by
  rw [weight_sum, (plug_leaves c t).sum_eq, List.sum_append, weight_sum]

theorem deepest_pair (t : Tree) (h : 0 < height t) :
    ∃ c a b, t = plug c (.fork (.leaf a) (.leaf b)) ∧
      height t = depth c + 1 ∧ outerHeight c ≤ height t := by
  induction t with
  | leaf w => simp [height] at h
  | fork l r il ir =>
    by_cases q : height r ≤ height l
    · by_cases h₁ : 0 < height l
      · obtain ⟨c,a,b,e,hd,ho⟩ := il h₁
        exact ⟨.left c r,a,b,by simp [plug,← e],by simp [height, depth, max_eq_left q, hd]; omega,
          by simp [outerHeight,height]; omega⟩
      · have zr : height r = 0 := by omega
        cases l <;> cases r <;> simp [height] at h₁ zr
        exact ⟨.hole,_,_,rfl,rfl,by simp [outerHeight,height]⟩
    · have h₁ : 0 < height r := by omega
      obtain ⟨c,a,b,e,hd,ho⟩ := ir h₁
      have q' : height l ≤ height r := by omega
      exact ⟨.right l c,a,b,by simp [plug,← e],by simp [height, depth, max_eq_right q', hd]; omega,
        by simp [outerHeight,height]; omega⟩

/-- The same edit restricted to leaves outside a fixed subtree. -/
theorem replace_context (c : Context) (a x : ℕ) (ha : a ∈ outside c) :
    ∃ u h, depth u = depth c ∧ (a :: outside u).Perm (x :: outside c) ∧
      h ≤ outerHeight c ∧ outerHeight u = outerHeight c ∧
      (∀ s, cost (plug u s) + a*h = cost (plug c s) + x*h) := by
  -- Strengthen the tree edit with preservation of shape height.
  have edit (t : Tree) (mt : a ∈ leaves t) :
      ∃ u h, (a :: leaves u).Perm (x :: leaves t) ∧ h ≤ height t ∧
        height u = height t ∧ cost u + a*h = cost t + x*h ∧ weight u + a = weight t + x := by
    induction t with
    | leaf w =>
      have e : a = w := by simpa [leaves] using mt
      subst w
      exact ⟨.leaf x,0,.swap ..,Nat.zero_le _,rfl,by simp [cost],Nat.add_comm ..⟩
    | fork l r il ir =>
      rw [leaves,List.mem_append] at mt
      rcases mt with hl | hr
      · obtain ⟨u,h,hperm,hh,eq,hc,hw⟩ := il hl
        refine ⟨.fork u r,h+1,?_,?_,by simp [height,eq],?_,?_⟩
        · simpa [leaves,List.cons_append] using hperm.append_right (leaves r)
        · simp only [height]; omega
        · simp only [cost, Nat.mul_succ]; omega
        · simp only [weight]; omega
      · obtain ⟨u,h,hperm,hh,eq,hc,hw⟩ := ir hr
        refine ⟨.fork l u,h+1,?_,?_,by simp [height,eq],?_,?_⟩
        · simp only [leaves]
          exact List.perm_middle.symm.trans ((hperm.append_left (leaves l)).trans List.perm_middle)
        · simp only [height]; omega
        · simp only [cost, Nat.mul_succ]; omega
        · simp only [weight]; omega
  induction c with
  | hole => simp [outside] at ha
  | left c r ih =>
    rw [outside,List.mem_append] at ha
    rcases ha with hm | hm
    · obtain ⟨u,h,hd,hp,hh,he,hc⟩ := ih hm
      have hw : (outside u).sum + a = (outside c).sum + x := by
        have := hp.sum_eq
        simp at this
        omega
      refine ⟨.left u r,h+1,by simp [depth,hd],?_,?_,by simp [outerHeight,he],?_⟩
      · simpa [outside,List.cons_append] using hp.append_right (leaves r)
      · simp only [outerHeight]; omega
      · intro t
        have := hc t
        simp only [plug,cost,plug_weight,Nat.mul_succ]; omega
    · obtain ⟨u,h,hp,hh,he,hc,hw⟩ := edit r hm
      refine ⟨.left c u,h+1,rfl,?_,?_,by simp [outerHeight,he],?_⟩
      · simp only [outside]
        exact List.perm_middle.symm.trans ((hp.append_left (outside c)).trans List.perm_middle)
      · simp only [outerHeight]; omega
      · intro t
        simp only [plug,cost,Nat.mul_succ]; omega
  | right l c ih =>
    rw [outside,List.mem_append] at ha
    rcases ha with hm | hm
    · obtain ⟨u,h,hp,hh,he,hc,hw⟩ := edit l hm
      refine ⟨.right u c,h+1,rfl,?_,?_,by simp [outerHeight,he],?_⟩
      · simpa [outside,List.cons_append] using hp.append_right (outside c)
      · simp only [outerHeight]; omega
      · intro t
        simp only [plug,cost,Nat.mul_succ]; omega
    · obtain ⟨u,h,hd,hp,hh,he,hc⟩ := ih hm
      have hw : (outside u).sum + a = (outside c).sum + x := by
        have := hp.sum_eq
        simp at this
        omega
      refine ⟨.right l u,h+1,by simp [depth,hd],?_,?_,by simp [outerHeight,he],?_⟩
      · simp only [outside]
        exact List.perm_middle.symm.trans ((hp.append_left (leaves l)).trans List.perm_middle)
      · simp only [outerHeight]; omega
      · intro t
        have := hc t
        simp only [plug,cost,plug_weight,Nat.mul_succ]; omega

theorem plug_cost (c : Context) (t : Tree) :
    cost (plug c t) = cost (plug c (.leaf 0)) + cost t + weight t * depth c := by
  induction c with
  | hole => simp [plug,cost,depth]
  | left c r ih => simp only [plug,cost,ih,plug_weight,weight,depth,Nat.mul_succ]; omega
  | right l c ih => simp only [plug,cost,ih,plug_weight,weight,depth,Nat.mul_succ]; omega

abbrev pair (x y : ℕ) := Tree.fork (.leaf x) (.leaf y)

theorem pair_cost (c : Context) (x y : ℕ) :
    cost (plug c (pair x y)) = cost (plug c (.leaf 0)) + (x+y)*(depth c+1) := by
  rw [plug_cost]
  simp only [cost,weight,Nat.mul_succ]; omega

/-- Swap a deepest leaf with a no-heavier leaf from the surrounding context. -/
theorem exchange (c : Context) (a x y : ℕ) (ha : a ∈ outside c)
    (le : a ≤ x) (bound : outerHeight c ≤ depth c+1) :
    ∃ u, depth u = depth c ∧ outerHeight u = outerHeight c ∧
      (a :: y :: outside u).Perm (x :: y :: outside c) ∧
      cost (plug u (pair a y)) ≤ cost (plug c (pair x y)) := by
  obtain ⟨u,h,hd,hp,hh,he,hc⟩ := replace_context c a x ha
  refine ⟨u,hd,he,?_,?_⟩
  · exact (List.Perm.swap _ _ _).trans ((hp.cons y).trans (.swap ..))
  · have eq := hc (pair x y)
    rw [pair_cost, pair_cost, hd] at eq
    rw [pair_cost, pair_cost, hd]
    have hn : (x-a)*h ≤ (x-a)*(depth c+1) := Nat.mul_le_mul_left _ (hh.trans bound)
    have hxa := Nat.sub_add_cancel le
    nlinarith only [eq, hn, hxa, hh.trans bound,
      Nat.mul_add h (x-a) a, Nat.add_mul (x-a) a h,
      Nat.add_mul (x-a) a (depth c+1),
      Nat.add_mul x y (depth c+1),
      Nat.add_mul a y (depth c+1)]

theorem pair_swap (c : Context) (x y : ℕ) :
    cost (plug c (pair x y)) = cost (plug c (pair y x)) := by
  simp only [pair_cost, Nat.add_comm x y]

/-- The two least frequencies can be moved to a deepest sibling pair. -/
theorem cheapest_siblings (a b : ℕ) (ws : List ℕ) (hab : a ≤ b) (hb : ∀ w ∈ ws, b ≤ w)
    (t : Tree) (ht : (leaves t).Perm (a::b::ws)) :
    ∃ c, (outside c).Perm ws ∧ cost (plug c (pair a b)) ≤ cost t := by
  have ha (x : ℕ) (hx : x ∈ a::b::ws) : a ≤ x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact hab.trans (hb x hx)
  have size := ht.length_eq
  obtain ⟨c,x,y,e,hd,ho⟩ := deepest_pair t (height_positive (by simp at size; omega))
  subst t
  have p : (x::y::outside c).Perm (a::b::ws) := by
    simpa [leaves,pair] using (plug_leaves c (pair x y)).symm.trans ht
  have moveA : ∃ u z, depth u = depth c ∧ outerHeight u = outerHeight c ∧
      (a::z::outside u).Perm (a::b::ws) ∧ cost (plug u (pair a z)) ≤ cost (plug c (pair x y)) := by
    by_cases ax : a = x
    · subst x; exact ⟨c,y,rfl,rfl,p,le_rfl⟩
    · by_cases ay : a = y
      · subst y
        exact ⟨c,x,rfl,rfl,(List.Perm.swap _ _ _).trans p,(pair_swap c x a).ge⟩
      · have am := p.mem_iff.mpr (show a ∈ a::b::ws by simp)
        have ao : a ∈ outside c := by simpa [ax,ay] using am
        obtain ⟨u,hd',ho',ep,ec⟩ := exchange c a x y ao
          (ha x (p.mem_iff.mp (by simp))) (ho.trans_eq hd)
        exact ⟨u,y,hd',ho',ep.trans p,ec⟩
  obtain ⟨u,z,hu,hv,up,uc⟩ := moveA
  have p' : (z::outside u).Perm (b::ws) := List.Perm.cons_inv up
  by_cases bz : b = z
  · subst z; exact ⟨u,List.Perm.cons_inv p',uc⟩
  · have bm := p'.mem_iff.mpr (show b ∈ b::ws by simp)
    have bo : b ∈ outside u := by simpa [bz] using bm
    have le : b ≤ z := by
      have hz := p'.mem_iff.mp (show z ∈ z :: outside u by simp)
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact hb _ hz
    obtain ⟨v,_,_,vp,vc⟩ := exchange u b z a bo le (by omega)
    have p'' : (b::a::outside v).Perm (b::a::ws) :=
      vp.trans ((List.Perm.swap _ _ _).trans (p'.cons a) |>.trans (.swap ..))
    exact ⟨v,List.Perm.cons_inv (List.Perm.cons_inv p''),
      (pair_swap v b a).symm.le.trans (vc.trans ((pair_swap u a z).symm.le.trans uc))⟩

theorem contract_cost (c : Context) (a b : ℕ) :
    cost (plug c (pair a b)) = cost (plug c (.leaf (a+b))) + (a+b) := by
  rw [pair_cost,plug_cost c (.leaf (a+b))]
  simp only [cost,weight,Nat.mul_succ]; omega

end CLRS.Greedy.Huffman
