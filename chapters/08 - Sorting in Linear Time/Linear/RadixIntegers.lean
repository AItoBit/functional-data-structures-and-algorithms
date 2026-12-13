import Linear.RadixCounting
import Linear.RadixStrings

/-! # Sorting nonnegative integers of variable length

Canonical digit words have a nonzero leading digit, except for zero,
represented here by the empty word. First sort lexicographically, then
stably sort by length. A shorter canonical word always denotes a
smaller integer and equal lengths compare lexicographically. -/
namespace CLRS.Linear.Radix.Strings

variable {b : ℕ}

def value : Word b → ℕ
  | [] => 0
  | z :: zs => z.val * b^zs.length + value zs

def Canonical : Word b → Prop
  | [] => True
  | z :: _ => 0 < z.val

theorem value_lt_pow {w : Word b} (_hb : 0 < b) : value w < b^w.length := by
  induction w with
  | nil => simp [value]
  | cons z zs ih =>
    change z.val*b^zs.length + value zs < b^(zs.length+1)
    rw [Nat.pow_succ,Nat.mul_comm z.val]
    have h := Nat.mul_le_mul_left (b^zs.length) (Nat.succ_le_of_lt z.isLt)
    rw [Nat.mul_succ] at h
    exact (Nat.add_lt_add_left ih _).trans_le h

theorem value_short {u v : Word b} (hb : 0 < b) (h : u.length < v.length)
    (hc : Canonical v) : value u < value v := by
  cases v with
  | nil => simp at h
  | cons z zs =>
    have e : u.length ≤ zs.length := by simp at h; omega
    change 0 < z.val at hc
    exact (value_lt_pow hb).trans_le ((Nat.pow_le_pow_right hb e).trans
      ((Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)))

theorem lex_value {u v : Word b} (hb : 0 < b) (h : List.Lex (· < ·) u v)
    (len : u.length = v.length) : value u < value v := by
  induction h with
  | nil => simp at len
  | @rel a as c cs h =>
    simp only [List.length_cons, Nat.succ.injEq] at len
    simp only [value,len]
    have e := Nat.mul_le_mul_right (b^cs.length) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at e
    have hu := value_lt_pow (w:=as) hb
    rw [len] at hu
    exact ((Nat.add_lt_add_left hu _).trans_le e).trans_le (Nat.le_add_right _ _)
  | @cons a as cs h ih =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    simp only [value,len]
    exact Nat.add_lt_add_left (ih len) _

def lengthKey (m : ℕ) (x : Word b) : Fin (m+1) :=
  ⟨min x.length m, by have := Nat.min_le_right x.length m; omega⟩

def numberSort (xs : List (Word b)) : List (Word b) :=
  Count.sort (lengthKey (potential xs)) (sort xs)

theorem number_perm (xs : List (Word b)) : (numberSort xs).Perm xs :=
  (Count.sort_perm _ _).trans (sort_spec xs).1

theorem number_sorted (hb : 0 < b) (xs : List (Word b)) (canonical : ∀ x ∈ xs, Canonical x) :
    (numberSort xs).Pairwise (fun a c => value a ≤ value c) := by
  let f : Word b → Fin (potential xs+1) := lengthKey (potential xs)
  have ord := (sort_spec xs).2.1
  have H := refine_order (R:=fun a c => a = c ∨ List.Lex (· < ·) a c)
    (Count.sort_sorted f (sort xs)) (fun v => by
      convert ord.filter (fun x => decide (f x = v)) using 1
      have e := Count.filter_sort f (sort xs) v
      convert e using 2; funext x; by_cases h : f x = v <;> simp [h])
  have exactKey (x : Word b) (hx : x ∈ numberSort xs) : (f x).val = x.length :=
    Nat.min_eq_left (member_length ((number_perm xs).mem_iff.mp hx))
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  let a := (numberSort xs)[i]
  let c := (numberSort xs)[j]
  have qa := exactKey a (List.getElem_mem hi)
  have qc := exactKey c (List.getElem_mem hj)
  have z : f a < f c ∨ (f a = f c ∧ (a = c ∨ List.Lex (· < ·) a c)) :=
    List.pairwise_iff_getElem.mp H i j hi hj hij
  rcases z with q|⟨q,h⟩
  · have hq : (f a).val < (f c).val := q
    rw [qa,qc] at hq
    exact (value_short hb hq (canonical _ ((number_perm xs).mem_iff.mp (List.getElem_mem hj)))).le
  · have hq := congrArg Fin.val q
    rw [qa,qc] at hq
    rcases h with e|e
    · exact le_of_eq (congrArg value e)
    · exact (lex_value hb e hq).le

def numberWork (xs : List (Word b)) :=
  work (potential xs) xs + Count.work (potential xs+1) (sort xs).length

theorem number_linear (xs : List (Word b)) :
    numberWork xs ≤ (8+2*b)*potential xs+2 := by
  unfold numberWork
  rw [Count.work_exact, (sort_spec xs).1.length_eq]
  have h := work_linear (potential xs) xs
  have l := length_le_potential xs
  rw [Nat.add_mul] at h ⊢
  omega

end CLRS.Linear.Radix.Strings
