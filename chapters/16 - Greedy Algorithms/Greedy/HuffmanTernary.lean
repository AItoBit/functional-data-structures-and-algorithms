import Greedy.Huffman
import Mathlib.Tactic.Linarith

/-! The ternary exchange does not depend on binary ties. The target consists
of three deepest siblings. The exchange fills their slots one by one while
the untouched weights stay in a context around them. -/
namespace CLRS.Greedy.Huffman.Ternary

inductive Tree where
  | leaf (w : ℕ)
  | fork (a b c : Tree)
  deriving Repr

def leaves : Tree → List ℕ
  | .leaf w => [w]
  | .fork a b c => leaves a ++ leaves b ++ leaves c

def weight (t : Tree) := (leaves t).sum

theorem node_weight (a b c : Tree) :
    weight (.fork a b c) = weight a + weight b + weight c := by simp [weight,leaves,List.sum_append,Nat.add_assoc]

def height : Tree → ℕ
  | .leaf _ => 0
  | .fork a b c => max (max (height a) (height b)) (height c) + 1

def cost : Tree → ℕ
  | .leaf _ => 0
  | .fork a b c => cost a + cost b + cost c + weight a + weight b + weight c

def triple (a b c : ℕ) : Tree := .fork (.leaf a) (.leaf b) (.leaf c)

inductive Context where
  | hole
  | layer (inner : Context) (b c : Tree)

def plug : Context → Tree → Tree
  | .hole, t => t
  | .layer c b r, t => .fork (plug c t) b r

def depth : Context → ℕ
  | .hole => 0
  | .layer c _ _ => depth c + 1

def outside : Context → List ℕ
  | .hole => []
  | .layer c b r => outside c ++ leaves b ++ leaves r

def outerHeight : Context → ℕ
  | .hole => 0
  | .layer c b r => max (max (outerHeight c) (height b)) (height r) + 1

theorem plug_leaves (c : Context) (t : Tree) :
    leaves (plug c t) = leaves t ++ outside c := by
  induction c with
  | hole => simp [plug,outside]
  | layer c b r ih => simp [plug,leaves,outside,ih,List.append_assoc]

theorem plug_weight (c : Context) (t : Tree) :
    weight (plug c t) = weight t + (outside c).sum := by
  simp [weight,plug_leaves,List.sum_append]

def Deep (t : Tree) :=
  ∃ c x y z, (leaves (plug c (triple x y z))).Perm (leaves t) ∧
    cost (plug c (triple x y z)) = cost t ∧
    height t = depth c + 1 ∧ outerHeight c ≤ height t

theorem deep_lift (a b c : Tree) (h : Deep a) (hb : height b ≤ height a) (hc : height c ≤ height a) :
    Deep (.fork a b c) := by
  obtain ⟨k,x,y,z,p,pc,ph,po⟩ := h
  have pw := p.sum_eq
  refine ⟨.layer k b c,x,y,z,?_,?_,?_,?_⟩
  · exact (p.append_right _).append_right _
  · simp only [plug,cost,pc,weight,pw]
  · rw [height,max_eq_left hb,max_eq_left hc,ph,depth]
  · simp only [outerHeight,height]; omega

theorem deep_transport {a b : Tree} (p : (leaves a).Perm (leaves b))
    (h : height a = height b) (c : cost a = cost b) (d : Deep a) : Deep b := by
  obtain ⟨ctx,x,y,z,hp,hc,hd,ho⟩ := d
  exact ⟨ctx,x,y,z,hp.trans p,hc.trans c,h.symm.trans hd,ho.trans_eq h⟩

theorem deepest (t : Tree) (ht : 0 < height t) : Deep t := by
  induction t with
  | leaf a => simp [height] at ht
  | fork a b c ia ib ic =>
    by_cases zero : max (max (height a) (height b)) (height c) = 0
    · have ha : height a = 0 := by omega
      have hb : height b = 0 := by omega
      have hc : height c = 0 := by omega
      cases a <;> cases b <;> cases c <;> simp [height] at ha hb hc
      exact ⟨.hole,_,_,_,List.Perm.refl _,rfl,rfl,by simp [outerHeight,height]⟩
    · by_cases ab : height b ≤ height a
      · by_cases ac : height c ≤ height a
        · exact deep_lift _ _ _ (ia (by omega)) ab ac
        · have ca : height a ≤ height c := by omega
          have cb : height b ≤ height c := by omega
          apply deep_transport (a:=.fork c a b) _ _ _ (deep_lift _ _ _ (ic (by omega)) ca cb)
          · simp only [leaves]
            simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=leaves c) (l₂:=leaves a ++ leaves b))
          · simp only [height]; omega
          · simp only [cost]; omega
      · by_cases bc : height c ≤ height b
        · have ba : height a ≤ height b := by omega
          apply deep_transport (a:=.fork b a c) _ _ _ (deep_lift _ _ _ (ib (by omega)) ba bc)
          · simp only [leaves]
            exact List.Perm.append_right _ List.perm_append_comm
          · simp only [height]; omega
          · simp only [cost]; omega
        · have ca : height a ≤ height c := by omega
          have cb : height b ≤ height c := by omega
          apply deep_transport (a:=.fork c a b) _ _ _ (deep_lift _ _ _ (ic (by omega)) ca cb)
          · simp only [leaves]
            simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=leaves c) (l₂:=leaves a ++ leaves b))
          · simp only [height]; omega
          · simp only [cost]; omega

theorem change_leaf (t : Tree) (x y : ℕ) (hm : x ∈ leaves t) :
    ∃ u h, (x::leaves u).Perm (y::leaves t) ∧
      height u = height t ∧ h ≤ height t ∧
      cost u + x*h = cost t + y*h ∧ weight u + x = weight t + y := by
  induction t with
  | leaf w =>
    have e : x = w := by simpa [leaves] using hm
    subst w
    exact ⟨.leaf y,0,.swap ..,rfl,Nat.zero_le _,by simp [cost],Nat.add_comm ..⟩
  | fork a b c ia ib ic =>
    simp only [leaves,List.mem_append] at hm
    rcases hm with (ha | hb) | hc
    · obtain ⟨u,h,p,he,hh,cp,wp⟩ := ia ha
      refine ⟨.fork u b c,h+1,?_,by simp [height,he],?_,?_,?_⟩
      · simpa [leaves,List.cons_append] using (p.append_right (leaves b)).append_right (leaves c)
      · simp only [height]; omega
      · simp only [cost,Nat.mul_succ]; omega
      · simp only [node_weight]; omega
    · obtain ⟨u,h,p,he,hh,cp,wp⟩ := ib hb
      refine ⟨.fork a u c,h+1,?_,by simp [height,he],?_,?_,?_⟩
      · have p' := List.perm_middle.symm.trans ((p.append_left (leaves a)).trans List.perm_middle)
        simpa [leaves,List.cons_append] using p'.append_right (leaves c)
      · simp only [height]; omega
      · simp only [cost,Nat.mul_succ]; omega
      · simp only [node_weight]; omega
    · obtain ⟨u,h,p,he,hh,cp,wp⟩ := ic hc
      refine ⟨.fork a b u,h+1,?_,by simp [height,he],?_,?_,?_⟩
      · simp only [leaves]
        exact List.perm_middle.symm.trans ((p.append_left _).trans List.perm_middle)
      · simp only [height]; omega
      · simp only [cost,Nat.mul_succ]; omega
      · simp only [node_weight]; omega

theorem change_context (c : Context) (x y : ℕ) (hm : x ∈ outside c) :
    ∃ u h, depth u = depth c ∧ outerHeight u = outerHeight c ∧ h ≤ outerHeight c ∧
      (x::outside u).Perm (y::outside c) ∧
      cost (plug u (.leaf 0)) + x*h = cost (plug c (.leaf 0)) + y*h := by
  induction c with
  | hole => contradiction
  | layer c a b ih =>
    simp only [outside,List.mem_append] at hm
    rcases hm with (hc | ha) | hb
    · obtain ⟨u,h,hd,he,hh,p,cp⟩ := ih hc
      have wp := p.sum_eq
      simp only [List.sum_cons] at wp
      refine ⟨.layer u a b,h+1,by simp [depth,hd],by simp [outerHeight,he],?_,?_,?_⟩
      · simp only [outerHeight]; omega
      · simpa [outside,List.cons_append] using (p.append_right _).append_right (leaves b)
      · simp only [plug,cost,plug_weight,Nat.mul_succ]
        omega
    · obtain ⟨u,h,p,he,hh,cp,wp⟩ := change_leaf a x y ha
      refine ⟨.layer c u b,h+1,rfl,by simp [outerHeight,he],?_,?_,?_⟩
      · simp only [outerHeight]; omega
      · have p' := List.perm_middle.symm.trans ((p.append_left (outside c)).trans List.perm_middle)
        simpa [outside,List.cons_append] using p'.append_right (leaves b)
      · simp only [plug,cost,Nat.mul_succ]; omega
    · obtain ⟨u,h,p,he,hh,cp,wp⟩ := change_leaf b x y hb
      refine ⟨.layer c a u,h+1,rfl,by simp [outerHeight,he],?_,?_,?_⟩
      · simp only [outerHeight]; omega
      · simp only [outside]
        exact List.perm_middle.symm.trans ((p.append_left _).trans List.perm_middle)
      · simp only [plug,cost,Nat.mul_succ]; omega

def charge (c : Context) (xs : List ℕ) :=
  cost (plug c (.leaf 0)) + xs.sum * (depth c + 1)

theorem charge_cons (c : Context) (x : ℕ) (xs : List ℕ) :
    charge c (x::xs) = charge c xs + x*(depth c+1) := by
  simp only [charge,List.sum_cons,Nat.add_mul]
  omega

theorem plug_cost (c : Context) (t : Tree) :
    cost (plug c t) = cost (plug c (.leaf 0)) + cost t + weight t * depth c := by
  induction c with
  | hole => simp [plug,cost,depth]
  | layer c a b ih =>
    simp only [plug,cost,ih,plug_weight,depth,Nat.mul_succ,show weight (.leaf 0) = 0 from rfl]
    omega

theorem triple_charge (c : Context) (a b z : ℕ) :
    cost (plug c (triple a b z)) = charge c [a,b,z] := by
  rw [plug_cost]
  simp only [triple,cost,charge,weight,leaves,List.sum_cons,List.sum_nil,List.singleton_append,List.cons_append,List.nil_append,Nat.mul_succ]
  omega

/-- Move a prescribed prefix of the sorted weight list into the deepest slots.
The proof also isolates why the same argument works for three children. -/
theorem fill_slots (want rest : List ℕ) (c : Context) (slots : List ℕ)
    (len : slots.length = want.length) (order : (want ++ rest).Pairwise (· ≤ ·))
    (p : (slots ++ outside c).Perm (want ++ rest)) (bound : outerHeight c ≤ depth c+1) :
    ∃ u, depth u = depth c ∧ (outside u).Perm rest ∧ charge u want ≤ charge c slots := by
  induction want generalizing c slots with
  | nil =>
    cases slots with
    | nil => exact ⟨c,rfl,p,le_rfl⟩
    | cons x xs => simp at len
  | cons a as ih =>
    cases slots with
    | nil => simp at len
    | cons x xs =>
      have q := List.pairwise_cons.mp order
      by_cases inside : a ∈ x::xs
      · let rem := (x::xs).erase a
        have move : (a::rem).Perm (x::xs) := (List.perm_cons_erase inside).symm
        have pr : (rem ++ outside c).Perm (as ++ rest) :=
          List.Perm.cons_inv ((move.append_right (outside c)).trans p)
        have lr : rem.length = as.length := by have := move.length_eq; simp at *; omega
        obtain ⟨u,hd,pn,le⟩ := ih c rem lr q.2 pr bound
        refine ⟨u,hd,pn,?_⟩
        -- Rewrite the aggregate of the rearranged slots.
        have old : charge c (a::rem) = charge c (x::xs) := by
          unfold charge
          rw [move.sum_eq]
        rw [← old,charge_cons,charge_cons,hd]
        omega
      · have hma := p.mem_iff.mpr (show a ∈ (a::as) ++ rest by simp)
        have hout : a ∈ outside c := (List.mem_append.mp hma).resolve_left inside
        have hx := p.mem_iff.mp (show x ∈ (x::xs) ++ outside c by simp)
        have leax : a ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact q.1 _ hx
        obtain ⟨u,h,hd,he,hh,pr,cp⟩ := change_context c a x hout
        have pnew : (xs ++ outside u).Perm (as ++ rest) := by
          apply List.Perm.cons_inv
          exact List.perm_middle.symm.trans (((pr.append_left xs).trans List.perm_middle).trans p)
        have lr : xs.length = as.length := by simpa using len
        obtain ⟨v,hv,pv,cv⟩ := ih u xs lr q.2 pnew (by omega)
        refine ⟨v,hv.trans hd,pv,?_⟩
        have improve : charge u (a::xs) ≤ charge c (x::xs) := by
          have hmul := Nat.mul_le_mul_left (x-a) (hh.trans bound)
          have hdiff := Nat.sub_add_cancel leax
          simp only [charge,List.sum_cons,Nat.add_mul,hd]
          nlinarith only [cp,hmul,hdiff,Nat.add_mul (x-a) a h,
            Nat.add_mul (x-a) a (depth c+1)]
        simp only [charge_cons] at improve ⊢
        rw [hv]
        omega


theorem cheapest_three (a b z : ℕ) (rest : List ℕ)
    (ord : ([a,b,z] ++ rest).Pairwise (· ≤ ·))
    (t : Tree) (same : (leaves t).Perm ([a,b,z] ++ rest)) :
    ∃ c, (outside c).Perm rest ∧ cost (plug c (.leaf (a+b+z))) + (a+b+z) ≤ cost t := by
  have pos : 0 < height t := by
    cases t with
    | leaf w => have h := same.length_eq; simp [leaves] at h
    | fork a b c => simp [height]
  obtain ⟨c,x,y,w,p,e,h,hc⟩ := deepest t pos
  have pp : ([x,y,w] ++ outside c).Perm ([a,b,z] ++ rest) := by
    simpa only [plug_leaves, show leaves (triple x y w) = [x,y,w] from rfl] using p.trans same
  obtain ⟨u,_,rem,bound⟩ := fill_slots [a,b,z] rest c [x,y,w] rfl ord pp (h ▸ hc)
  refine ⟨u,rem,?_⟩
  rw [← e,triple_charge,plug_cost]
  simp only [charge,cost,List.sum_cons,List.sum_nil,Nat.add_zero,
    show ∀ v, weight (.leaf v) = v from fun v => Nat.add_zero v,Nat.mul_succ] at bound ⊢
  rw [← Nat.add_assoc] at bound
  simpa only [Nat.add_assoc] using bound

def sort (q : List Tree) : List Tree :=
  q.mergeSort (fun a b => decide (weight a ≤ weight b))

theorem sort_perm (q : List Tree) : (sort q).Perm q := List.mergeSort_perm _ _

theorem sort_order (q : List Tree) : (sort q).Pairwise (fun a b => weight a ≤ weight b) := by
  simpa [sort] using List.sorted_mergeSort
    (le := fun (a b : Tree) => decide (weight a ≤ weight b))
    (fun a b c ab bc => decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
    (fun a b => by simpa using le_total (weight a) (weight b)) q

/-- Merge three least-weight trees at each pass. For an even alphabet the
caller first adds a dummy symbol with weight zero. -/
def run : ℕ → List Tree → Tree
  | 0, q => q.headD (.leaf 0)
  | fuel+1, q =>
    match sort q with
    | a :: b :: z :: rest => run fuel (.fork a b z :: rest)
    | q' => q'.headD (.leaf 0)

def contents (q : List Tree) := q.flatMap leaves

def forestCost (q : List Tree) := (q.map cost).sum

theorem contents_perm {q r : List Tree} (h : q.Perm r) : (contents q).Perm (contents r) :=
  h.flatMap (fun x _ => List.Perm.refl (leaves x))

theorem forestCost_perm {q r : List Tree} (h : q.Perm r) : forestCost q = forestCost r :=
  (h.map cost).sum_eq

theorem merged_leaves {a b z : Tree} {rest : List Tree} :
    contents (.fork a b z :: rest) = contents (a :: b :: z :: rest) := by
  simp [contents,leaves,List.append_assoc]

theorem merged_cost {a b z : Tree} {rest : List Tree} :
    forestCost (.fork a b z :: rest) = forestCost (a :: b :: z :: rest) + (weight a + weight b + weight z) := by
  simp [forestCost,cost]; omega

theorem run_spec (fuel : ℕ) (q : List Tree) (odd : q.length % 2 = 1) (enough : q.length ≤ fuel) :
    (leaves (run fuel q)).Perm (contents q) ∧
      ∀ tree : Tree, (leaves tree).Perm (q.map weight) →
        cost (run fuel q) ≤ forestCost q + cost tree := by
  induction fuel generalizing q with
  | zero => omega
  | succ fuel ih =>
    have p := sort_perm q
    have order := sort_order q
    cases e : sort q with
    | nil =>
      rw [e] at p
      have h := p.length_eq
      simp at h
      omega
    | cons a xs =>
      cases xs with
      | nil =>
        rw [e] at p
        rw [run,e]
        exact ⟨by simpa [contents] using contents_perm p,
          fun tree _ => by rw [←forestCost_perm p]; simp [forestCost]⟩
      | cons b ys =>
        cases ys with
        | nil =>
          rw [e] at p
          have h := p.length_eq
          simp at h
          omega
        | cons z rest =>
          rw [e] at p order
          have hlen := p.length_eq
          have nextlen : (.fork a b z :: rest : List Tree).length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢
            omega
          have nextOdd : (.fork a b z :: rest : List Tree).length % 2 = 1 := by
            simp only [List.length_cons] at hlen ⊢
            omega
          obtain ⟨keyperm,best⟩ := ih (.fork a b z :: rest) nextOdd nextlen
          rw [run,e]
          refine ⟨keyperm.trans (merged_leaves ▸ contents_perm p),?_⟩
          intro tree ht
          have ordered : ([weight a,weight b,weight z] ++ rest.map weight).Pairwise (· ≤ ·) :=
            List.pairwise_map.mpr order
          have same : (leaves tree).Perm ([weight a,weight b,weight z] ++ rest.map weight) :=
            ht.trans (p.map weight).symm
          obtain ⟨c,cp,cc⟩ := cheapest_three _ _ _ _ ordered tree same
          have hp : (leaves (plug c (.leaf (weight a+weight b+weight z)))).Perm
              ((.fork a b z :: rest : List Tree).map weight) := by
            rw [plug_leaves]
            simpa only [node_weight,List.map_cons,leaves,List.singleton_append] using
              cp.cons (weight a+weight b+weight z)
          have bound := best (plug c (.leaf (weight a+weight b+weight z))) hp
          rw [merged_cost, forestCost_perm p] at bound
          change cost (run fuel (.fork a b z :: rest)) ≤ forestCost q + cost tree
          omega

def pad (weights : List ℕ) : List ℕ :=
  if weights.length % 2 = 1 then weights else weights ++ [0]

def encode (weights : List ℕ) : Tree :=
  run (pad weights).length ((pad weights).map Tree.leaf)

theorem contents_leaf (weights : List ℕ) : contents (weights.map Tree.leaf) = weights := by
  induction weights with
  | nil => rfl
  | cons w ws ih => simpa [contents,leaves,List.flatMap_cons] using congrArg (w :: ·) ih

theorem weight_leaf (weights : List ℕ) : (weights.map Tree.leaf).map weight = weights := by
  induction weights with
  | nil => rfl
  | cons w ws ih => simp [weight,leaves,ih]

theorem cost_leaf (weights : List ℕ) : forestCost (weights.map Tree.leaf) = 0 := by
  induction weights with
  | nil => rfl
  | cons w ws ih => simpa [forestCost,cost] using ih

/-- The greedy ternary construction minimizes weighted path length among
full ternary trees over the alphabet, padded by one zero when necessary. -/
theorem encode_optimal (weights : List ℕ) :
    (leaves (encode weights)).Perm (pad weights) ∧ ∀ t, (leaves t).Perm (pad weights) →
      cost (encode weights) ≤ cost t := by
  have odd : (pad weights).length % 2 = 1 := by
    unfold pad
    split
    · assumption
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  obtain ⟨p,o⟩ := run_spec (pad weights).length ((pad weights).map Tree.leaf)
    (by simpa using odd) (by simp)
  refine ⟨by simpa [encode,contents_leaf] using p,?_⟩
  intro t ht
  have b := o t (by rw [weight_leaf]; exact ht)
  simpa [encode,cost_leaf] using b

end CLRS.Greedy.Huffman.Ternary
