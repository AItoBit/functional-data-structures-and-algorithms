import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Nat.Defs

namespace CLRS.VEB.BinaryBits

def Bits : ℕ → Type
  | 0 => Bool
  | h+1 => Bool × Bits h × Bits h

def nonempty : {h : ℕ} → Bits h → Bool
  | 0, b => b
  | _+1, p => p.1

def branch {h : ℕ} (a b : Bits h) : Bits (h+1) :=
  (nonempty a || nonempty b, a, b)

def empty : (h : ℕ) → Bits h
  | 0 => false
  | h+1 => branch (empty h) (empty h)

def Valid : {h : ℕ} → Bits h → Prop
  | 0, _ => True
  | _+1, (flag,a,b) => flag = (nonempty a || nonempty b) ∧ Valid a ∧ Valid b

theorem empty_valid (h : ℕ) : Valid (empty h) := by
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨rfl,ih,ih⟩

def member : {h : ℕ} → Bits h → ℕ → Bool
  | 0, p, x => x == 0 && p
  | h+1, (_,a,b), x =>
    if x < 2^h then member a x else member b (x-2^h)

def set (v : Bool) : {h : ℕ} → Bits h → ℕ → Bits h
  | 0, p, x => if x = 0 then v else p
  | h+1, (_,a,b), x =>
    if x < 2^h then branch (set v a x) b else branch a (set v b (x-2^h))

theorem set_valid (v : Bool) (x : ℕ) (p : Bits h) (hp : Valid p) :
    Valid (set v p x) := by
  induction h generalizing x with
  | zero => trivial
  | succ h ih =>
    obtain ⟨flag,a,b⟩ := p
    have ⟨_,ha,hb⟩ := hp
    rw [set]
    split
    · exact ⟨rfl,ih x a ha,hb⟩
    · exact ⟨rfl,ha,ih (x-2^h) b hb⟩

theorem member_bound (p : Bits h) (x : ℕ) (hx : member p x = true) : x < 2^h := by
  induction h generalizing x with
  | zero => simpa [member] using (Bool.and_eq_true_iff.mp hx).1
  | succ h ih =>
    obtain ⟨flag,a,b⟩ := p
    rw [member] at hx
    by_cases lt : x < 2^h
    · exact lt.trans_le (by rw [pow_succ]; omega)
    · rw [if_neg lt] at hx
      have := ih b _ hx
      rw [pow_succ]
      omega

theorem member_set (v : Bool) (p : Bits h) (x y : ℕ) (hx : x < 2^h) :
    member (set v p x) y = if y = x then v else member p y := by
  induction h generalizing x y with
  | zero =>
    have ex : x = 0 := by simpa using hx
    subst x
    by_cases hy : y = 0
    · simp [set,member,hy]
    · have hFalse : (y == 0) = false := Bool.eq_false_iff.mpr (fun z => hy (beq_iff_eq.mp z))
      simp [set,member,hy,hFalse]
  | succ h ih =>
    obtain ⟨flag,a,b⟩ := p
    rw [pow_succ] at hx
    by_cases aₓ : x < 2^h <;> by_cases aᵧ : y < 2^h
    · simpa only [set,member,branch,if_pos aₓ,if_pos aᵧ] using ih a x y aₓ
    · have ne : y ≠ x := by omega
      simp [set,member,branch,aₓ,aᵧ,ne]
    · have ne : y ≠ x := by omega
      simp [set,member,branch,aₓ,aᵧ,ne]
    · have eq : y-2^h = x-2^h ↔ y=x := by omega
      simpa only [set,member,branch,if_neg aₓ,if_neg aᵧ,eq] using ih b (x-2^h) (y-2^h) (by omega)

theorem nonempty_iff (p : Bits h) (hp : Valid p) :
    nonempty p = true ↔ ∃ x, member p x = true := by
  induction h with
  | zero =>
    change p = true ↔ _
    exact ⟨fun hb => ⟨0,by simp [member,hb]⟩,fun ⟨x,hx⟩ => (Bool.and_eq_true_iff.mp hx).2⟩
  | succ h ih =>
    obtain ⟨flag,a,b⟩ := p
    have ⟨eq,ha,hb⟩ := hp
    change flag = true ↔ _
    rw [eq,Bool.or_eq_true,ih a ha,ih b hb]
    constructor
    · rintro (⟨x,hx⟩ | ⟨x,hx⟩)
      · exact ⟨x, by simpa [member,member_bound a x hx] using hx⟩
      · exact ⟨2^h+x,by simpa [member,show ¬ 2^h+x < 2^h by omega] using hx⟩
    · rintro ⟨x,hx⟩
      simp only [member] at hx
      split at hx
      · exact .inl ⟨x,hx⟩
      · exact .inr ⟨x-2^h,hx⟩

/-- Descend through the leftmost occupied child. -/
def minimum : {h : ℕ} → Bits h → Option ℕ
  | 0, b => if (show Bool from b) then some 0 else none
  | h+1, (flag,a,b) =>
    if !flag then none else
    if nonempty a then minimum a else (minimum b).map (2^h + ·)

def maximum : {h : ℕ} → Bits h → Option ℕ
  | 0, b => if (show Bool from b) then some 0 else none
  | h+1, (flag,a,b) =>
    if !flag then none else
    if nonempty b then (maximum b).map (2^h + ·) else maximum a

def lowerBound : {h : ℕ} → Bits h → ℕ → Option ℕ
  | 0, b, x => if (x == 0) && b then some 0 else none
  | h+1, (flag,a,b), x =>
    if !flag then none else
    if x < 2^h then (lowerBound a x).or ((minimum b).map (2^h + ·))
    else (lowerBound b (x-2^h)).map (2^h + ·)

def upperBound : {h : ℕ} → Bits h → ℕ → Option ℕ
  | 0, b, _ => if (show Bool from b) then some 0 else none
  | h+1, (flag,a,b), x =>
    if !flag then none else
    if x < 2^h then upperBound a x
    else ((upperBound b (x-2^h)).map (2^h + ·)).or (maximum a)

def successor (p : Bits h) (x : ℕ) : Option ℕ := lowerBound p (x+1)
def predecessor (p : Bits h) (x : ℕ) : Option ℕ :=
  if x = 0 then none else upperBound p (x-1)

def demo : Bits 4 :=
  [2,3,4,5,7,14,15].foldl (fun p x => set true p x) (empty 4)

theorem figure20_1 : predecessor demo 14 = some 7 := by decide

end CLRS.VEB.BinaryBits
