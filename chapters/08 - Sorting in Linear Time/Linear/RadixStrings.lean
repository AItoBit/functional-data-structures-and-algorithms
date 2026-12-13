import Mathlib.Tactic.Ring
import Linear.Count
import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Variable-length strings

The alphabet is a fixed finite set. Every local pass emits empty suffixes
and groups the remaining words on the next character, removing that
character before recursion. -/
namespace CLRS.Linear.Radix.Strings

variable {b : ℕ}
abbrev Word (b : ℕ) := List (Fin b)

def peel : List (Word b) → ℕ × List (Fin b × Word b)
  | [] => (0,[])
  | [] :: xs => let p := peel xs; (p.1+1,p.2)
  | (a :: w) :: xs => let p := peel xs; (p.1,(a,w)::p.2)

def restore (t : Fin b × Word b) := t.1 :: t.2

theorem peel_perm (xs : List (Word b)) :
    ((List.replicate (peel xs).1 []) ++ (peel xs).2.map restore).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons w xs ih =>
    cases w with
    | nil => simpa [peel,List.replicate_succ] using ih.cons []
    | cons a w =>
      simpa only [peel,List.map_cons,List.perm_middle] using
        (List.perm_middle.trans (ih.cons (a::w)) :
          (List.replicate (peel xs).1 [] ++ (a::w) :: (peel xs).2.map restore).Perm ((a::w)::xs))

def suffixes (v : Vector (List (Fin b × Word b)) b) (a : Fin b) : List (Word b) :=
  v[a.val].map Prod.snd

def groups (xs : List (Word b)) := Count.gather Prod.fst (peel xs).2

def output (f : List (Word b) → List (Word b)) (xs : List (Word b)) : List (Word b) :=
  let v := groups xs
  List.replicate (peel xs).1 [] ++
    (List.finRange b).flatMap (fun a => (f (suffixes v a)).map (List.cons a))

def msd : ℕ → List (Word b) → List (Word b)
  | 0, xs => xs
  | d+1, xs => if xs.isEmpty then [] else output (msd d) xs

theorem restore_group (xs : List (Word b)) (a : Fin b) :
    (suffixes (groups xs) a).map (List.cons a) = (groups xs)[a.val].map restore := by
  rw [suffixes,List.map_map]
  apply List.map_congr_left
  intro t ht
  have e : t.1 = a := by
    have H := Count.gather_eq (α := Fin b × Word b) Prod.fst (peel xs).2 a
    change t ∈ (Count.gather Prod.fst (peel xs).2)[a.val] at ht
    rw [H] at ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  simp [restore,e]

theorem output_perm (f : List (Word b) → List (Word b))
    (hf : ∀ l, (f l).Perm l) (xs : List (Word b)) :
    (output f xs).Perm xs := by
  unfold output
  have h : ((List.finRange b).flatMap (fun a => (f (suffixes (groups xs) a)).map (List.cons a))).Perm
      ((List.finRange b).flatMap (fun a => (groups xs)[a.val].map restore)) := by
    induction List.finRange b with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons,List.flatMap_cons,← restore_group]
      exact ((hf _).map _).append ih
  have e : (List.finRange b).flatMap (fun a => (groups xs)[a.val].map restore) =
      (Count.sort Prod.fst (peel xs).2).map restore := by
    simp [Count.sort, groups, List.map_flatMap]
  rw [e] at h
  exact ((List.Perm.refl _).append
    (h.trans ((Count.sort_perm Prod.fst (peel xs).2).map _))).trans (peel_perm xs)

theorem msd_perm (d : ℕ) (xs : List (Word b)) : (msd d xs).Perm xs := by
  induction d generalizing xs with
  | zero => exact List.Perm.refl _
  | succ d ih =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact output_perm _ ih _

def Ordered (xs : List (Word b)) : Prop :=
  xs.Pairwise (fun a c => a = c ∨ List.Lex (· < ·) a c)

theorem suffix_mem {xs : List (Word b)} {a : Fin b} {w : Word b}
    (hw : w ∈ suffixes (groups xs) a) : a::w ∈ xs := by
  have h : a::w ∈ (suffixes (groups xs) a).map (List.cons a) := List.mem_map.mpr ⟨w,hw,rfl⟩
  apply (output_perm id (List.Perm.refl) xs).mem_iff.mp
  apply List.mem_append.mpr
  exact Or.inr (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,h⟩)

theorem output_ordered (f : List (Word b) → List (Word b)) (xs : List (Word b))
    (h : ∀ a, Ordered (f (suffixes (groups xs) a))) : Ordered (output f xs) := by
  unfold output Ordered
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    simp
  · apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro a _
      have e := h a
      rw [List.pairwise_map]
      exact e.imp (fun q => q.elim (fun h => Or.inl (congrArg (List.cons a) h))
        (fun h => Or.inr (.cons h)))
    · apply (List.pairwise_lt_finRange b).imp
      intro a c h₁ u hu v hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
      exact Or.inr (.rel h₁)
  · intro a ha x _
    have e := List.eq_of_mem_replicate ha
    subst a
    exact (List.lex_nil_or_eq_nil x).symm.imp Eq.symm id

theorem msd_ordered (d : ℕ) (xs : List (Word b))
    (h : ∀ x ∈ xs, x.length ≤ d) : Ordered (msd d xs) := by
  induction d generalizing xs with
  | zero =>
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    change _ = _ ∨ _
    left
    have a := h xs[i] (List.getElem_mem hi)
    have c := h xs[j] (List.getElem_mem hj)
    exact (List.length_eq_zero_iff.mp (by omega : xs[i].length = 0)).trans
      (List.length_eq_zero_iff.mp (by omega : xs[j].length = 0)).symm
  | succ d ih =>
    rw [msd]
    split
    · exact .nil
    apply output_ordered
    intro a
    apply ih
    intro w hw
    have e := h _ (suffix_mem hw)
    simp only [List.length_cons] at e
    omega


/-- Count a terminal marker as one symbol, including for an empty word. -/
def potential (xs : List (Word b)) : ℕ := (xs.map (fun x => x.length+1)).sum

theorem potential_perm {xs ys : List (Word b)} (p : xs.Perm ys) : potential xs = potential ys :=
  (p.map _).sum_eq

theorem length_le_potential (xs : List (Word b)) : xs.length ≤ potential xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => simp only [potential,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem member_length {xs : List (Word b)} {x : Word b} (h : x ∈ xs) :
    x.length ≤ potential xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [potential,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem prepend_potential (a : Fin b) (xs : List (Word b)) :
    potential (xs.map (List.cons a)) = potential xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    change (x.length+1+1) + potential (xs.map (List.cons a)) =
      (x.length+1) + potential xs + (xs.length+1)
    rw [ih]
    omega

theorem potential_append (xs ys : List (Word b)) :
    potential (xs ++ ys) = potential xs + potential ys := by
  simp [potential,List.sum_append]

theorem potential_flatMap (f : Fin b → List (Word b)) (xs : List (Fin b)) :
    potential (xs.flatMap f) = (xs.map fun a => potential (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,potential_append,ih]

theorem potential_replicate (n : ℕ) :
    potential (List.replicate n ([] : Word b)) = n := by simp [potential,List.map_replicate]

theorem residual (xs : List (Word b)) :
    ((List.finRange b).map (fun a => potential (suffixes (groups xs) a))).sum + xs.length =
      potential xs := by
  have H := potential_perm (output_perm id (List.Perm.refl) xs)
  unfold output at H
  rw [potential_append,potential_replicate,potential_flatMap] at H
  simp_rw [id_eq,prepend_potential] at H
  have L := (output_perm id (List.Perm.refl) xs).length_eq
  simp only [output,List.length_append,List.length_replicate,List.length_flatMap,id_eq,List.length_map] at L
  rw [List.sum_map_add] at H
  omega

/-- At each nonempty call, charge one inspection per word, the bucket
initialization / traversal, and one dispatch / restoration per word.
Empty buckets do no work except for their already charged bucket visit. -/
def work : ℕ → List (Word b) → ℕ
  | 0, _ => 0
  | d+1, xs =>
    if xs.isEmpty then 0
    else 4*xs.length+2*b + ((List.finRange b).map (fun a => work d (suffixes (groups xs) a))).sum

theorem work_linear (d : ℕ) (xs : List (Word b)) :
    work d xs ≤ (4+2*b)*potential xs := by
  induction d generalizing xs with
  | zero => simp [work]
  | succ d ih =>
    rw [work]
    split
    · omega
    · rename_i h
      let S := ((List.finRange b).map (fun a => potential (suffixes (groups xs) a))).sum
      have P := residual xs
      change S + xs.length = potential xs at P
      have L : 1 ≤ xs.length := by cases xs <;> simp_all
      have u : ((List.finRange b).map (fun a => work d (suffixes (groups xs) a))).sum ≤
          (4+2*b)*S := by
        unfold S
        generalize List.finRange b = l
        induction l with
        | nil => exact le_rfl
        | cons a l it =>
          simp only [List.map_cons,List.sum_cons,Nat.mul_add]
          exact Nat.add_le_add (ih _) it
      have v : 4*xs.length+2*b ≤ (4+2*b)*xs.length := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ L) _
      rw [← P,Nat.mul_add]
      exact (Nat.add_le_add v u).trans_eq (Nat.add_comm _ _)

/-- The total digit-plus-terminal count supplies enough fuel without
requiring a preliminary maximum-length computation. -/
def sort (xs : List (Word b)) := msd (potential xs) xs

theorem sort_spec (xs : List (Word b)) :
    (sort xs).Perm xs ∧ Ordered (sort xs) ∧ work (potential xs) xs ≤ (4+2*b)*potential xs :=
  ⟨msd_perm _ _, msd_ordered _ _ (fun _ => member_length), work_linear _ _⟩

theorem potential_eq (xs : List (Word b)) :
    potential xs = (xs.map List.length).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [potential,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem nonempty_work_linear (xs : List (Word b))
    (h : ∀ w ∈ xs, w ≠ []) :
    work (potential xs) xs ≤ (8+4*b) * (xs.map List.length).sum := by
  have rows : xs.length ≤ (xs.map List.length).sum := by
    induction xs with
    | nil => rfl
    | cons w ws ih =>
      have hw := List.length_pos_iff.mpr (h w (by simp))
      have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have hmass : potential xs ≤ 2 * (xs.map List.length).sum := by rw [potential_eq]; omega
  exact (work_linear _ _).trans ((Nat.mul_le_mul_left _ hmass).trans_eq (by ring))

end CLRS.Linear.Radix.Strings
