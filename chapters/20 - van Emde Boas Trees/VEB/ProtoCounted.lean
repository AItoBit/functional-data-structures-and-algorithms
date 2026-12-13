import VEB.ProtoDelete
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

namespace CLRS.VEB.Proto

def CountTree : ℕ → Type
  | 0 => ℕ × (Bool × Bool)
  | h+1 => ℕ × (CountTree h × (Fin (width h) → CountTree h))

def count : {h : ℕ} → CountTree h → ℕ
  | 0, (n,_) => n
  | _+1, (n,_) => n

def forget : {h : ℕ} → CountTree h → Tree h
  | 0, (_,p) => p
  | _+1, (_,s,cs) => (forget s,fun i => forget (cs i))

def bit (b : Bool) : ℕ := if b then 1 else 0

def countEmpty : (h : ℕ) → CountTree h
  | 0 => (0,false,false)
  | h+1 => (0,countEmpty h,fun _ => countEmpty h)

/-- Change one bit, updating cached population counts on both visited
branches. The returned flag is the old bit. A zero count clears the
parent summary entry without scanning the child tree. -/
def setCounted : {h : ℕ} → CountTree h → Fin (width h) → Bool → CountTree h × Bool
  | 0, (_n,a,b), x, value =>
    if x.val = 0 then ((bit value + bit b,value,b),a)
    else ((bit a + bit value,a,value),b)
  | _+1, (n,s,cs), x, value =>
    let i := hi x
    let (c,old) := setCounted (cs i) (lo x) value
    let (s',_) := setCounted s i (decide (count c ≠ 0))
    let n' := n + bit value - bit old
    ((n',s',fun j => if j = i then c else cs j),old)

def countedInsert (p : CountTree h) (x : Fin (width h)) := (setCounted p x true).1
def countedErase (p : CountTree h) (x : Fin (width h)) := (setCounted p x false).1

def Counts : {h : ℕ} → CountTree h → Prop
  | 0, (n,a,b) => n = bit a + bit b
  | _+1, (n,s,cs) =>
    Counts s ∧ (∀ i, Counts (cs i)) ∧ n = ∑ i, count (cs i)

@[simp] theorem count_empty (h : ℕ) : count (countEmpty h) = 0 := by cases h <;> rfl

theorem countEmpty_counts (h : ℕ) : Counts (countEmpty h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Counts (countEmpty h) ∧ (∀ _ : Fin (width h), Counts (countEmpty h)) ∧
      0 = ∑ _ : Fin (width h), count (countEmpty h)
    simp [ih]

theorem setCounted_old (p : CountTree h) (x : Fin (width h)) (v : Bool) :
    (setCounted p x v).2 = member (forget p) x := by
  induction h with
  | zero =>
    rcases p with ⟨n,a,b⟩
    simp [setCounted,member,forget]
    split <;> rfl
  | succ h ih =>
    rcases p with ⟨n,s,cs⟩
    exact ih _ _

theorem setCounted_nonempty_if_member (p : CountTree h) (x : Fin (width h))
    (v : Counts p) (e : member (forget p) x = true) : 0 < count p := by
  induction h with
  | zero =>
    rcases p with ⟨n,a,b⟩
    change n = bit a + bit b at v
    change 0 < n
    simp [member,forget] at e
    split at e <;> simp [e,bit] at v <;> omega
  | succ h ih =>
    rcases p with ⟨n,s,cs⟩
    obtain ⟨_,hc,en⟩ := v
    have hc' := ih (cs (hi x)) (lo x) (hc _) e
    have le : count (cs (hi x)) ≤ ∑ j, count (cs j) :=
      Finset.single_le_sum (f:=fun i => count (cs i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    change 0 < n
    omega

theorem countZero_iff (p : CountTree h) (v : Counts p) :
    count p = 0 ↔ ∀ x, member (forget p) x = false := by
  refine ⟨?_,?_⟩
  · intro hn x
    cases e : member (forget p) x
    · rfl
    · have hp := setCounted_nonempty_if_member p x v e
      omega
  · intro all
    induction h with
    | zero =>
      rcases p with ⟨n,a,b⟩
      have ha := all ⟨0,by decide⟩
      have hb := all ⟨1,by decide⟩
      change a = false at ha
      change b = false at hb
      subst a
      subst b
      exact v
    | succ h ih =>
      rcases p with ⟨n,s,cs⟩
      obtain ⟨_,cv,eq⟩ := v
      change n = 0
      rw [eq]
      apply Finset.sum_eq_zero
      intro i _
      apply ih _ (cv i)
      intro x
      have hx := all (combine i x)
      simpa only [forget,member,hi_combine,lo_combine] using hx

theorem setCounted_member (p : CountTree h) (x y : Fin (width h)) (v : Bool) :
    member (forget (setCounted p x v).1) y =
      if y = x then v else member (forget p) y := by
  induction h with
  | zero =>
    rcases p with ⟨_,a,b⟩
    cases x with
    | mk x hx =>
      cases y with
      | mk y hy =>
        change x < 2 at hx
        change y < 2 at hy
        have ex : x = 0 ∨ x = 1 := by omega
        have ey : y = 0 ∨ y = 1 := by omega
        rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;>
          simp [setCounted,forget,member,Fin.mk.injEq]
  | succ h ih =>
    rcases p with ⟨n,s,cs⟩
    by_cases e : hi y = hi x
    · have xy : lo y = lo x ↔ y = x := by
        refine ⟨fun l => ?_, fun h => congrArg lo h⟩
        simpa using congrArg₂ combine e l
      simp only [setCounted,forget,member,if_pos e,ih,xy]
      rw [e]
    · have ne : y ≠ x := fun eq => e (congrArg hi eq)
      simp only [setCounted,forget,member,if_neg e,if_neg ne]

theorem sum_update (f : Fin n → ℕ) (i : Fin n) (value : ℕ) :
    (∑ j, if j = i then value else f j) + f i = (∑ j, f j) + value := by
  let g := fun j => if j = i then value else f j
  have gf : ∑ j ∈ (Finset.univ.erase i), g j =
      ∑ j ∈ (Finset.univ.erase i), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact if_neg (Finset.mem_erase.mp hj).1
  have gsum := Finset.sum_erase_add (f:=g) Finset.univ (Finset.mem_univ i)
  have fsum := Finset.sum_erase_add (f:=f) Finset.univ (Finset.mem_univ i)
  change (∑ j, g j) + f i = _
  rw [← gsum, ← fsum, gf]
  simp [g, Nat.add_right_comm]

theorem setCounted_counts (p : CountTree h) (x : Fin (width h)) (value : Bool)
    (v : Counts p) :
    Counts (setCounted p x value).1 ∧
      count (setCounted p x value).1 + bit (setCounted p x value).2 = count p + bit value := by
  induction h generalizing value with
  | zero =>
    rcases p with ⟨n,a,b⟩
    change n = bit a + bit b at v
    unfold setCounted
    split <;> simp [Counts,count,v,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | succ h ih =>
    rcases p with ⟨n,s,cs⟩
    obtain ⟨sv,cv,ns⟩ := v
    let i := hi x
    let edit := setCounted (cs i) (lo x) value
    let child := edit.1
    let old := edit.2
    have ch := ih (cs i) (lo x) value (cv i)
    have sh := ih s i (decide (count child ≠ 0)) sv
    have chsize : count child + bit old = count (cs i) + bit value := ch.2
    have hh := sum_update (fun j => count (cs j)) i (count child)
    have hf : (∑ j, count (if j = i then child else cs j)) =
        ∑ j, if j = i then count child else count (cs j) := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> rfl
    rw [← hf, ← ns] at hh
    have le : count (cs i) ≤ n := by
      rw [ns]
      exact Finset.single_le_sum (f:=fun i => count (cs i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    change (Counts (setCounted s i (decide (count child ≠ 0))).1 ∧
        (∀ j, Counts (if j = i then child else cs j)) ∧
        n + bit value - bit old = ∑ j, count (if j = i then child else cs j)) ∧
        n + bit value - bit old + bit old = n + bit value
    refine ⟨⟨sh.1, ?_, by omega⟩, by omega⟩
    intro j
    split
    · exact ch.1
    · exact cv j

theorem setCounted_valid (p : CountTree h) (x : Fin (width h)) (value : Bool)
    (c : Counts p) (v : Valid (forget p)) :
    Valid (forget (setCounted p x value).1) := by
  induction h generalizing value with
  | zero => trivial
  | succ h ih =>
    rcases p with ⟨n,s,cs⟩
    obtain ⟨sc,cc,_⟩ := c
    obtain ⟨sv,cv,ss⟩ := v
    let i := hi x
    let child := (setCounted (cs i) (lo x) value).1
    let ns := (setCounted s i (decide (count child ≠ 0))).1
    change Valid (forget ns) ∧ (∀ j, Valid (forget (if j = i then child else cs j))) ∧ _
    refine ⟨ih _ _ _ sc sv, ?_, ?_⟩
    · intro j
      split
      · exact ih _ _ _ (cc i) (cv i)
      · exact cv j
    · intro j
      change member (forget ns) j = true ↔ ∃ k, member (forget (if j = i then child else cs j)) k = true
      dsimp only [ns]
      rw [setCounted_member]
      by_cases e : j = i
      · simp only [if_pos e,decide_eq_true_eq]
        have c' := (setCounted_counts (cs i) (lo x) value (cc i)).1
        simp only [Ne, countZero_iff child c']
        constructor
        · intro hn
          by_contra he
          apply hn
          intro k
          cases h : member (forget child) k
          · rfl
          · exact (he ⟨k,h⟩).elim
        · rintro ⟨k,h⟩ all
          have no := all k
          simp [h] at no
      · rw [if_neg e, if_neg e]
        exact ss j

end CLRS.VEB.Proto
