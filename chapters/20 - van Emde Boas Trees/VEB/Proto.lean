import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace CLRS.VEB.Proto

/-- At height zero the width has two positions. Each level squares its
child width, giving the square-root decomposition of a proto-vEB tree. -/
def width : ℕ → ℕ
  | 0 => 2
  | h+1 => width h * width h

theorem universe_pos (h : ℕ) : 0 < width h := by
  induction h with
  | zero => decide
  | succ h ih => exact Nat.mul_pos ih ih

def hi (x : Fin (width (h+1))) : Fin (width h) :=
  ⟨x.val / width h, (Nat.div_lt_iff_lt_mul (universe_pos h)).2 x.isLt⟩

def lo (x : Fin (width (h+1))) : Fin (width h) :=
  ⟨x.val % width h, Nat.mod_lt _ (universe_pos h)⟩

def combine (i j : Fin (width h)) : Fin (width (h+1)) :=
  ⟨i.val * width h + j.val, by
    change i.val * width h + j.val < width h * width h
    calc
      _ < i.val * width h + width h := Nat.add_lt_add_left j.isLt _
      _ = (i.val+1) * width h := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem combine_parts (x : Fin (width (h+1))) : combine (hi x) (lo x) = x := by
  apply Fin.ext
  exact Nat.div_add_mod' _ _

@[simp] theorem hi_combine (i j : Fin (width h)) : hi (combine i j) = i := by
  apply Fin.ext
  change (i.val * width h + j.val) / width h = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (universe_pos h),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

@[simp] theorem lo_combine (i j : Fin (width h)) : lo (combine i j) = j := by
  apply Fin.ext
  change (i.val * width h + j.val) % width h = j.val
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]

/-- The cluster index space is finite and fixed. Functions provide
persistent cluster slots, with initialization shared by all empty slots. -/
def Tree : ℕ → Type
  | 0 => Bool × Bool
  | h+1 => Tree h × (Fin (width h) → Tree h)

def empty : (h : ℕ) → Tree h
  | 0 => (false,false)
  | h+1 => (empty h, fun _ => empty h)

def member : {h : ℕ} → Tree h → Fin (width h) → Bool
  | 0, (a,b), x => if x.val = 0 then a else b
  | _+1, (_,cs), x => member (cs (hi x)) (lo x)

@[simp] theorem empty_member (h : ℕ) (x : Fin (width h)) :
    member (empty h) x = false := by
  induction h with
  | zero => simp [member,empty]
  | succ h ih => exact ih (lo x)

def Valid : {h : ℕ} → Tree h → Prop
  | 0, _ => True
  | _+1, (s,cs) =>
      Valid s ∧ (∀ i, Valid (cs i)) ∧
        ∀ i, member s i = true ↔ ∃ j, member (cs i) j = true

@[simp] theorem empty_valid (h : ℕ) : Valid (empty h) := by
  induction h with
  | zero => trivial
  | succ h ih => simp [Valid,empty,ih]

/-- Insert in both the located child and its summary. -/
def insert : {h : ℕ} → Tree h → Fin (width h) → Tree h
  | 0, (a,b), x => if x.val = 0 then (true,b) else (a,true)
  | _+1, (s,cs), x =>
    let i := hi x
    (insert s i, fun j => if j = i then insert (cs i) (lo x) else cs j)

theorem member_insert (p : Tree h) (x y : Fin (width h)) :
    member (insert p x) y = true ↔ y = x ∨ member p y = true := by
  induction h with
  | zero =>
    cases p with
    | mk a b =>
      cases x with
      | mk x hx =>
        cases y with
        | mk y hy =>
          change x < 2 at hx
          change y < 2 at hy
          have xx : x = 0 ∨ x = 1 := by omega
          have yy : y = 0 ∨ y = 1 := by omega
          rcases xx with rfl | rfl <;> rcases yy with rfl | rfl <;>
            simp [member,insert,Fin.mk.injEq]
  | succ h ih =>
    cases p with
    | mk s cs =>
      by_cases e : hi y = hi x
      · have xy : lo y = lo x ↔ y = x := by
          refine ⟨fun l => ?_, fun h => congrArg lo h⟩
          simpa using congrArg₂ combine e l
        simp only [insert,member,if_pos e,ih,xy]
        rw [e]
      · have ne : y ≠ x := fun eq => e (congrArg hi eq)
        simp only [insert,member,if_neg e,ne,false_or]

theorem insert_valid (p : Tree h) (x : Fin (width h)) (v : Valid p) :
    Valid (insert p x) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    cases p with
    | mk s cs =>
      obtain ⟨sv,cv,ss⟩ := v
      change Valid (insert s (hi x)) ∧
        (∀ i, Valid (if i = hi x then insert (cs (hi x)) (lo x) else cs i)) ∧ _
      refine ⟨ih _ _ sv, ?_, ?_⟩
      · intro i
        split
        · exact ih _ _ (cv _)
        · exact cv _
      · intro i
        by_cases e : i = hi x
        · subst i
          simp only [member_insert, true_or, if_true, ↓reduceIte]
          exact ⟨fun _ => ⟨lo x, .inl rfl⟩, fun _ => trivial⟩
        · simpa only [member_insert,e,false_or,if_neg e] using ss i

end CLRS.VEB.Proto
