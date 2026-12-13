import Augment.Interval
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith

namespace CLRS.Augment.Interval

/-- Prefer the left subtree whenever its maximum can reach the query, even
when the current entry overlaps. The answer then has minimum low endpoint. -/
def first [LinearOrder α] (mode : Mode) (q : Entry α) : Tree α → Option (Entry α) × Nat
  | .nil => (none,0)
  | .branch l x _ r =>
    if MayReach mode q l then
      let ans := first mode q l
      (ans.1,ans.2+1)
    else if Overlap mode q x then (some x,1)
    else
      let ans := first mode q r
      (ans.1,ans.2+1)

theorem first_spec [LinearOrder α] (mode : Mode) (q : Entry α) {t : Tree α} (ht : Valid t) :
    ((first mode q t).1 = none ↔ ¬ HasHit mode q t) ∧ (first mode q t).2 ≤ height t ∧
    ∀ x, (first mode q t).1 = some x → x ∈ inorder t ∧ Overlap mode q x ∧
      ∀ y ∈ inorder t, Overlap mode q y → x.low ≤ y.low := by
  induction ht with
  | nil => simp [first, HasHit, inorder, height]
  | @branch l r a m vl vr ho vc il ir =>
    rw [first]
    split
    · rename_i h
      refine ⟨il.1.trans (not_congr (left_preferred vl.cert ho h)).symm,
        Nat.succ_le_succ (il.2.1.trans (le_max_left ..)), ?_⟩
      intro x hx
      obtain ⟨hm,hv,hmin⟩ := il.2.2 x hx
      refine ⟨mem_branch.mpr (Or.inl hm), hv, ?_⟩
      intro y hy hyv
      rcases mem_branch.mp hy with hyl | rfl | hyr
      · exact hmin y hyl hyv
      · exact ordered_left ho hm
      · exact (ordered_left ho hm).trans (ordered_right ho hyr)
    · rename_i h
      split
      · rename_i ha
        refine ⟨by simp; exact ⟨a, mem_branch.mpr (Or.inr (Or.inl rfl)),ha⟩,
          Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        intro x hx
        cases hx
        refine ⟨mem_branch.mpr (Or.inr (Or.inl rfl)),ha,?_⟩
        intro y hy hyv
        rcases mem_branch.mp hy with hyl | rfl | hyr
        · exact (h ((mayReach_iff vl.cert).mpr ⟨y,hyl,hyv.2⟩)).elim
        · exact le_rfl
        · exact ordered_right ho hyr
      · rename_i ha
        refine ⟨ir.1.trans (not_congr (right_preferred vl.cert ha h)).symm,
          Nat.succ_le_succ (ir.2.1.trans (le_max_right ..)), ?_⟩
        intro x hx
        obtain ⟨hm,hv,hmin⟩ := ir.2.2 x hx
        refine ⟨mem_branch.mpr (Or.inr (Or.inr hm)),hv,?_⟩
        intro y hy hyv
        rcases mem_branch.mp hy with hyl | rfl | hyr
        · exact (h ((mayReach_iff vl.cert).mpr ⟨y,hyl,hyv.2⟩)).elim
        · exact (ha hyv).elim
        · exact hmin y hyr hyv

def hits [LinearOrder α] (mode : Mode) (q : Entry α) (t : Tree α) :=
  (inorder t).filter fun x => decide (Overlap mode q x)

def visit [LinearOrder α] (mode : Mode) (q x : Entry α) : List (Entry α) :=
  if Overlap mode q x then [x] else []

theorem hits_branch [LinearOrder α] (mode : Mode) (q x : Entry α) (l r : Tree α) (m : α) :
    hits mode q (.branch l x m r) = hits mode q l ++ (visit mode q x ++ hits mode q r) := by
  simp only [hits,inorder,List.filter_append,List.filter_cons,decide_eq_true_eq,visit]
  split <;> rfl

theorem hits_empty [LinearOrder α] (mode : Mode) (q : Entry α) (t : Tree α)
    (none : ¬ HasHit mode q t) : hits mode q t = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx hh
  exact none ⟨x,hx,of_decide_eq_true hh⟩

theorem has_hit_of_reach [LinearOrder α] {mode : Mode} {q : Entry α} {t : Tree α}
    (ht : Certified t) (h : MayReach mode q t)
    (bounds : ∀ x ∈ inorder t, Reaches mode x.low q.high) : HasHit mode q t := by
  obtain ⟨x,hx,hreach⟩ := (mayReach_iff ht).mp h
  exact ⟨x,hx,bounds x hx,hreach⟩

theorem hits_pos [LinearOrder α] {mode : Mode} {q : Entry α} {t : Tree α}
    (h : HasHit mode q t) : 0 < (hits mode q t).length := by
  obtain ⟨x,hx,hov⟩ := h
  have hm : x ∈ hits mode q t := List.mem_filter.mpr ⟨hx,decide_eq_true hov⟩
  exact List.length_pos_of_mem hm

/-- Enumeration reads the current maximum before exploring a subtree.
The metered work counts nodes that pass this cache test. Rejected subtree
root tests contribute at most one plus twice the metered work. The
difference-list continuation lets each output cell be emitted once. -/
def reportInto [LinearOrder α] (mode : Mode) (q : Entry α) :
    Tree α → List (Entry α) → List (Entry α) × Nat
  | .nil, out => (out,0)
  | .branch l x m r, out =>
    if ¬ Reaches mode q.low m then (out,0)
    else if Reaches mode x.low q.high then
      let right := reportInto mode q r out
      let ans := reportInto mode q l (visit mode q x ++ right.1)
      (ans.1,ans.2 + right.2 + 1)
    else
      let ans := reportInto mode q l out
      (ans.1,ans.2 + 1)

def report [LinearOrder α] (mode : Mode) (q : Entry α) (t : Tree α) :=
  reportInto mode q t []

theorem report_spec_into [LinearOrder α] (mode : Mode) (q : Entry α) {t : Tree α} (ht : Valid t)
    (out : List (Entry α)) : (reportInto mode q t out).1 = hits mode q t ++ out := by
  induction ht generalizing out with
  | nil => rfl
  | @branch l r x m vl vr ho vc il ir =>
    rw [reportInto]
    split
    · rename_i h
      have no : ¬ HasHit mode q (.branch l x m r) := fun ⟨y,hy,hov⟩ =>
        h (reaches_upper hov.2 (vc.1 y hy))
      simp only [hits_empty _ _ _ no, List.nil_append]
    · rename_i h
      split
      · rw [hits_branch]
        change (reportInto mode q l _).1 = _
        rw [il,ir]
        simp only [List.append_assoc]
      · rename_i hright
        have no : ¬ HasHit mode q r := fun ⟨y,hy,hov⟩ =>
          hright (reaches_lower (ordered_right ho hy) hov.1)
        have hout : visit mode q x = [] := if_neg (fun hov => hright hov.1)
        rw [hits_branch, hits_empty _ _ _ no,hout]
        simpa only [List.nil_append,List.append_nil] using il out

def size : Tree α → Nat
  | .nil => 0
  | .branch l _ _ r => size l + size r + 1

theorem report_cost [LinearOrder α] (mode : Mode) (q : Entry α) {t : Tree α} (ht : Valid t)
    (out : List (Entry α)) :
    (reportInto mode q t out).2 ≤ size t ∧
    (reportInto mode q t out).2 ≤ ((hits mode q t).length+1) * height t ∧
    ((∀ x ∈ inorder t, Reaches mode x.low q.high) →
      (reportInto mode q t out).2 ≤ (hits mode q t).length * height t) := by
  induction ht generalizing out with
  | nil => simp [reportInto,size,height]
  | @branch l r x m vl vr ho vc il ir =>
    rw [reportInto, hits_branch]
    simp only [List.length_append, size, height]
    split
    · exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ => Nat.zero_le _⟩
    · rename_i check
      have reaches : Reaches mode q.low m := not_not.mp check
      have has : HasHit mode q (.branch l x m r) ∨
          ¬ (∀ y ∈ inorder (.branch l x m r), Reaches mode y.low q.high) := by
        classical
        by_cases b : ∀ y ∈ inorder (.branch l x m r), Reaches mode y.low q.high
        · exact Or.inl (has_hit_of_reach vc ⟨m,rfl,reaches⟩ b)
        · exact Or.inr b
      let h := max (height l) (height r)
      split
      · rename_i hx
        let ro := reportInto mode q r out
        let lo := reportInto mode q l (visit mode q x ++ ro.1)
        change lo.2 + ro.2 + 1 ≤ size l + size r + 1 ∧ _ 
        have il' := il (visit mode q x ++ ro.1)
        have ir' := ir out
        have lb := il'.2.2 (fun y hy => reaches_lower (ordered_left ho hy) hx)
        have cl : lo.2 ≤ size l := il'.1
        have cr : ro.2 ≤ size r := ir'.1
        refine ⟨by omega, ?_, ?_⟩
        · have hl := lb.trans (Nat.mul_le_mul_left _ (le_max_left (height l) (height r)))
          have hr := ir'.2.1.trans (Nat.mul_le_mul_left _ (le_max_right (height l) (height r)))
          change lo.2 + ro.2 + 1 ≤ _ * (h+1)
          have htot : (hits mode q l).length + ((hits mode q r).length+1) ≤
              (hits mode q l).length + ((visit mode q x).length + (hits mode q r).length) + 1 := by omega
          rw [Nat.mul_succ]
          have hb := Nat.mul_le_mul_right h htot
          rw [Nat.add_mul] at hb
          change lo.2 ≤ (hits mode q l).length * h at hl
          change ro.2 ≤ ((hits mode q r).length+1) * h at hr
          omega
        · intro all
          have hr := (ir'.2.2 (fun y hy => all y (mem_branch.mpr (Or.inr (Or.inr hy))))).trans
            (Nat.mul_le_mul_left _ (le_max_right (height l) (height r)))
          have hl := lb.trans (Nat.mul_le_mul_left _ (le_max_left (height l) (height r)))
          have pos : 0 < (hits mode q l).length + ((visit mode q x).length + (hits mode q r).length) := by
            have hh := hits_pos (has_hit_of_reach vc ⟨m,rfl,reaches⟩ all)
            rw [hits_branch, List.length_append, List.length_append] at hh
            exact hh
          change lo.2 + ro.2 + 1 ≤ _ * (h+1)
          rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]
          change lo.2 ≤ (hits mode q l).length * h at hl
          change ro.2 ≤ (hits mode q r).length * h at hr
          omega
      · rename_i hx
        have il' := il out
        refine ⟨by omega, ?_, fun all => (hx (all x (mem_branch.mpr (Or.inr (Or.inl rfl))))).elim⟩
        have hl := il'.2.1.trans (Nat.mul_le_mul_left _ (le_max_left (height l) (height r)))
        change (reportInto mode q l out).2 + 1 ≤ _ * (h+1)
        rw [Nat.mul_succ]
        have e : (hits mode q l).length + 1 ≤
            (hits mode q l).length + ((visit mode q x).length + (hits mode q r).length) + 1 := by omega
        exact (Nat.add_le_add_right (hl.trans (Nat.mul_le_mul_right h e)) _).trans (by omega)

/-- Lexicographic order distinguishes intervals that have equal low endpoints. -/
def key (x : Entry α) : α ×ₗ α := toLex (x.low,x.high)

theorem key_injective : Function.Injective (@key α) := by
  intro x y h
  cases x; cases y
  simpa [key] using h

theorem key_low [LinearOrder α] {x y : Entry α} (h : key x ≤ key y) : x.low ≤ y.low := by
  rw [key,key,Prod.Lex.toLex_le_toLex] at h
  exact h.elim le_of_lt (fun he => he.1.le)

def exactSearch [LinearOrder α] (q : Entry α) : Tree α → Bool × Nat
  | .nil => (false,0)
  | .branch l x _ r =>
    if key q = key x then (true,1)
    else
      let a := if key q < key x then exactSearch q l else exactSearch q r
      (a.1,a.2+1)

theorem exactSearch_spec [LinearOrder α] (q : Entry α) (t : Tree α)
    (h : (inorder t).Pairwise fun x y => key x ≤ key y) :
    ((exactSearch q t).1 = true ↔ q ∈ inorder t) ∧ (exactSearch q t).2 ≤ height t := by
  induction t with
  | nil => simp [exactSearch,inorder,height]
  | branch l x m r il ir =>
    rw [exactSearch]
    have hl := (List.pairwise_append.mp h).1
    have hr := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).2
    have left (hy : q ∈ inorder l) : key q ≤ key x :=
      (List.pairwise_append.mp h).2.2 _ hy _ (List.mem_cons_self ..)
    have right (hy : q ∈ inorder r) : key x ≤ key q :=
      (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 _ hy
    split
    · rename_i e
      have eq := key_injective e
      subst q
      simp only [true_iff, mem_branch, eq_self, true_or, or_true, height]
      exact ⟨trivial,Nat.succ_le_succ (Nat.zero_le _)⟩
    · rename_i ne
      have neq : q ≠ x := fun e => ne (congrArg key e)
      split
      · rename_i lt
        have nr : q ∉ inorder r := fun hr => (not_le_of_gt lt) (right hr)
        exact ⟨(il hl).1.trans (by simp [mem_branch,neq,nr]),
          Nat.succ_le_succ ((il hl).2.trans (le_max_left ..))⟩
      · rename_i nlt
        have nl : q ∉ inorder l := fun hl =>
          nlt (lt_of_le_of_ne (left hl) ne)
        exact ⟨(ir hr).1.trans (by simp [mem_branch,neq,nl]),
          Nat.succ_le_succ ((ir hr).2.trans (le_max_right ..))⟩

end CLRS.Augment.Interval
