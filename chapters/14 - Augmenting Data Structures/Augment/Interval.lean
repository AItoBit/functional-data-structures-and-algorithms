import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Set.Basic

namespace CLRS.Augment.Interval

@[ext] structure Entry (α : Type*) where
  low : α
  high : α
  deriving DecidableEq, Repr

inductive Mode where
  | closed | open
  deriving DecidableEq

def Reaches [LE α] [LT α] (m : Mode) (x y : α) : Prop :=
  match m with
  | .closed => x ≤ y
  | .open => x < y

instance [LinearOrder α] (m : Mode) (x y : α) : Decidable (Reaches m x y) :=
  match m with
  | .closed => inferInstanceAs (Decidable (x ≤ y))
  | .open => inferInstanceAs (Decidable (x < y))

def Overlap [LE α] [LT α] (m : Mode) (q x : Entry α) : Prop :=
  Reaches m x.low q.high ∧ Reaches m q.low x.high

instance [LinearOrder α] (m : Mode) (q x : Entry α) : Decidable (Overlap m q x) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem reaches_upper [LinearOrder α] {m : Mode} {a b c : α}
    (h : Reaches m a b) (le : b ≤ c) : Reaches m a c := by
  cases m
  · exact (show a ≤ b from h).trans le
  · exact (show a < b from h).trans_le le

theorem reaches_lower [LinearOrder α] {m : Mode} {a b c : α}
    (le : a ≤ b) (h : Reaches m b c) : Reaches m a c := by
  cases m
  · exact le.trans h
  · exact le.trans_lt h

theorem closed_iff [LinearOrder α] (q x : Entry α) (hq : q.low ≤ q.high)
    (hx : x.low ≤ x.high) :
    Overlap .closed q x ↔ ∃ z, z ∈ Set.Icc q.low q.high ∧ z ∈ Set.Icc x.low x.high := by
  constructor
  · rintro ⟨hl, hh⟩
    exact ⟨max q.low x.low, ⟨le_max_left .., max_le hq hl⟩,
      ⟨le_max_right .., max_le hh hx⟩⟩
  · rintro ⟨z, hz, hm⟩
    exact ⟨hm.1.trans hz.2, hz.1.trans hm.2⟩

theorem open_iff [LinearOrder α] [DenselyOrdered α] (q x : Entry α)
    (hq : q.low < q.high) (hx : x.low < x.high) :
    Overlap .open q x ↔ ∃ z, z ∈ Set.Ioo q.low q.high ∧ z ∈ Set.Ioo x.low x.high := by
  constructor
  · rintro ⟨hl, hh⟩
    obtain ⟨z, ha, hb⟩ := exists_between (lt_min (max_lt hq hl) (max_lt hh hx))
    exact ⟨z, ⟨(le_max_left ..).trans_lt ha, hb.trans_le (min_le_left ..)⟩,
      ⟨(le_max_right ..).trans_lt ha, hb.trans_le (min_le_right ..)⟩⟩
  · rintro ⟨z, hz, hm⟩
    exact ⟨hm.1.trans hz.2, hz.1.trans hm.2⟩

inductive Tree (α : Type*) where
  | nil
  | branch (left : Tree α) (entry : Entry α) (maximum : α) (right : Tree α)
  deriving Repr

def inorder : Tree α → List (Entry α)
  | .nil => []
  | .branch l x _ r => inorder l ++ x :: inorder r

def height : Tree α → Nat
  | .nil => 0
  | .branch l _ _ r => max (height l) (height r) + 1

def maximum : Tree α → Option α
  | .nil => none
  | .branch _ _ m _ => some m

def Certified [LE α] (t : Tree α) : Prop :=
  match maximum t with
  | none => inorder t = []
  | some m => (∀ x ∈ inorder t, x.high ≤ m) ∧ ∃ x ∈ inorder t, x.high = m

def Ordered [LE α] (t : Tree α) := (inorder t).Pairwise fun a b => a.low ≤ b.low

inductive Valid [LE α] : Tree α → Prop
  | nil : Valid .nil
  | branch {l r : Tree α} {x : Entry α} {m : α} :
      Valid l → Valid r → Ordered (.branch l x m r) → Certified (.branch l x m r) →
      Valid (.branch l x m r)

theorem Valid.cert [LE α] {t : Tree α} (h : Valid t) : Certified t := by
  cases h with
  | nil => rfl
  | branch _ _ _ c => exact c

theorem mem_branch {l r : Tree α} {x y : Entry α} {m : α} :
    y ∈ inorder (.branch l x m r) ↔ y ∈ inorder l ∨ y = x ∨ y ∈ inorder r := by
  simp [inorder]

theorem ordered_left [LE α] {l r : Tree α} {x : Entry α} {m : α}
    (h : Ordered (.branch l x m r)) {y : Entry α} (hy : y ∈ inorder l) : y.low ≤ x.low :=
  (List.pairwise_append.mp h).2.2 _ hy _ (List.mem_cons_self ..)

theorem ordered_right [LE α] {l r : Tree α} {x : Entry α} {m : α}
    (h : Ordered (.branch l x m r)) {y : Entry α} (hy : y ∈ inorder r) : x.low ≤ y.low :=
  (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 _ hy

def MayReach [LE α] [LT α] (mode : Mode) (q : Entry α) (t : Tree α) : Prop :=
  ∃ m, maximum t = some m ∧ Reaches mode q.low m

instance [LinearOrder α] (mode : Mode) (q : Entry α) (t : Tree α) :
    Decidable (MayReach mode q t) :=
  match h : maximum t with
  | none => isFalse (fun ⟨m, hm, _⟩ => by rw [h] at hm; contradiction)
  | some m => decidable_of_iff (Reaches mode q.low m) ⟨fun hm => ⟨m,h,hm⟩,
      fun ⟨n, hn, hr⟩ => Option.some.inj (h.symm.trans hn) ▸ hr⟩

theorem mayReach_iff [LinearOrder α] {mode : Mode} {q : Entry α} {t : Tree α}
    (ht : Certified t) : MayReach mode q t ↔ ∃ x ∈ inorder t, Reaches mode q.low x.high := by
  cases h : maximum t with
  | none => simp [Certified, h] at ht; simp [MayReach, h, ht]
  | some m =>
    have ht' : (∀ x ∈ inorder t, x.high ≤ m) ∧ ∃ x ∈ inorder t, x.high = m := by
      simpa [Certified,h] using ht
    constructor
    · rintro ⟨n,hn,hr⟩
      have ne : m = n := Option.some.inj (h.symm.trans hn)
      subst n
      obtain ⟨x,hx,he⟩ := ht'.2
      exact ⟨x,hx,he ▸ hr⟩
    · rintro ⟨x,hx,hr⟩
      exact ⟨m,h,reaches_upper hr (ht'.1 x hx)⟩

def HasHit [LE α] [LT α] (mode : Mode) (q : Entry α) (t : Tree α) : Prop :=
  ∃ x ∈ inorder t, Overlap mode q x

/-- Single-path descent. With closed intervals the left threshold is inclusive;
with open intervals it is strict. The result also counts visited data nodes. -/
def search [LinearOrder α] (mode : Mode) (q : Entry α) : Tree α → Option (Entry α) × Nat
  | .nil => (none,0)
  | .branch l x _ r =>
    if Overlap mode q x then (some x,1)
    else let ans := if MayReach mode q l then search mode q l else search mode q r
         (ans.1,ans.2+1)

theorem left_preferred [LinearOrder α] {mode : Mode} {q x : Entry α} {l r : Tree α} {m : α}
    (hl : Certified l) (ho : Ordered (.branch l x m r)) (reach : MayReach mode q l) :
    HasHit mode q (.branch l x m r) ↔ HasHit mode q l := by
  constructor
  · rintro ⟨y,hy,hov⟩
    rcases mem_branch.mp hy with hyl | rfl | hyr
    · exact ⟨y,hyl,hov⟩
    · obtain ⟨a,ha,hr⟩ := (mayReach_iff hl).mp reach
      exact ⟨a,ha,reaches_lower (ordered_left ho ha) hov.1,hr⟩
    · obtain ⟨a,ha,hr⟩ := (mayReach_iff hl).mp reach
      exact ⟨a,ha,reaches_lower ((ordered_left ho ha).trans (ordered_right ho hyr)) hov.1,hr⟩
  · rintro ⟨y,hy,hov⟩
    exact ⟨y,mem_branch.mpr (Or.inl hy),hov⟩

theorem right_preferred [LinearOrder α] {mode : Mode} {q x : Entry α} {l r : Tree α} {m : α}
    (hl : Certified l) (root : ¬ Overlap mode q x) (reach : ¬ MayReach mode q l) :
    HasHit mode q (.branch l x m r) ↔ HasHit mode q r := by
  constructor
  · rintro ⟨y,hy,hov⟩
    rcases mem_branch.mp hy with hyl | rfl | hyr
    · exact (reach ((mayReach_iff hl).mpr ⟨y,hyl,hov.2⟩)).elim
    · exact (root hov).elim
    · exact ⟨y,hyr,hov⟩
  · rintro ⟨y,hy,hov⟩
    exact ⟨y,mem_branch.mpr (Or.inr (Or.inr hy)),hov⟩

theorem search_spec [LinearOrder α] (mode : Mode) (q : Entry α) {t : Tree α} (ht : Valid t) :
    ((search mode q t).1 = none ↔ ¬ HasHit mode q t) ∧
    (∀ y, (search mode q t).1 = some y → y ∈ inorder t ∧ Overlap mode q y) ∧
    (search mode q t).2 ≤ height t := by
  induction ht with
  | nil => simp [search, HasHit, inorder, height]
  | @branch l r x m hl hr ho cert il ir =>
    rw [search]
    split
    · rename_i h
      exact ⟨by simp; exact ⟨x,mem_branch.mpr (Or.inr (Or.inl rfl)),h⟩,
        fun y hy => by cases hy; exact ⟨mem_branch.mpr (Or.inr (Or.inl rfl)),h⟩,
        Nat.succ_le_succ (Nat.zero_le _)⟩
    · rename_i h
      split
      · rename_i hl'
        exact ⟨il.1.trans (not_congr (left_preferred hl.cert ho hl')).symm,
          fun y hy => let hy' := il.2.1 y hy; ⟨mem_branch.mpr (Or.inl hy'.1),hy'.2⟩,
          Nat.succ_le_succ (il.2.2.trans (le_max_left ..))⟩
      · rename_i hl'
        exact ⟨ir.1.trans (not_congr (right_preferred hl.cert h hl')).symm,
          fun y hy => let hy' := ir.2.1 y hy; ⟨mem_branch.mpr (Or.inr (Or.inr hy'.1)),hy'.2⟩,
          Nat.succ_le_succ (ir.2.2.trans (le_max_right ..))⟩

end CLRS.Augment.Interval
