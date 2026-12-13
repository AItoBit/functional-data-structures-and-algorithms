import Sorting.Merge
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Natural merge sort run detection, Chapter 2 (§2.6). -/

namespace FunctionalDataStructures.Sorting

universe u

variable {α : Type u} [LinearOrder α]

/-!
Ascending runs accumulate a difference list. Descending runs use ordinary cons
to reverse a strictly descending sequence. At a failed comparison, the next
run starts at the unconsumed element.
-/
mutual
  def runs : List α → List (List α)
    | [] => []
    | [a] => [[a]]
    | a :: b :: xs => if b < a then desc b [a] xs else asc b (a :: ·) xs
  termination_by xs => 2 * xs.length

  def asc (a : α) (dl : List α → List α) : List α → List (List α)
    | [] => [dl [a]]
    | b :: bs => if b < a then dl [a] :: runs (b :: bs)
      else asc b (dl ∘ (a :: ·)) bs
  termination_by xs => 2 * xs.length + 1

  def desc (a : α) (acc : List α) : List α → List (List α)
    | [] => [a :: acc]
    | b :: bs => if b < a then desc b (a :: acc) bs
      else (a :: acc) :: runs (b :: bs)
  termination_by xs => 2 * xs.length + 1
end

mutual
  def Cruns : List α → Nat
    | [] => 0
    | [_] => 0
    | a :: b :: xs => 1 + if b < a then Cdesc b xs else Casc b xs
  termination_by xs => 2 * xs.length

  def Casc (a : α) : List α → Nat
    | [] => 0
    | b :: bs => 1 + if b < a then Cruns (b :: bs) else Casc b bs
  termination_by xs => 2 * xs.length + 1

  def Cdesc (a : α) : List α → Nat
    | [] => 0
    | b :: bs => 1 + if b < a then Cdesc b bs else Cruns (b :: bs)
  termination_by xs => 2 * xs.length + 1
end

/-- A difference list represents appending a fixed list on the left. -/
def IsDList (dl : List α → List α) (pre : List α) : Prop :=
  ∀ tail, dl tail = pre ++ tail

omit [LinearOrder α] in
private theorem dlist_extend {dl : List α → List α} {pre : List α}
    (h : IsDList dl pre) (a : α) : IsDList (dl ∘ (a :: ·)) (pre ++ [a]) := by
  intro tail
  simpa only [Function.comp_apply, List.append_assoc, List.singleton_append] using h (a :: tail)

mutual
  theorem runs_shape (xs : List α) :
      (runs xs).flatten.Perm xs ∧ (runs xs).length ≤ xs.length := by
    match xs with
    | [] => simp [runs]
    | [a] => simp [runs]
    | a :: b :: xs =>
      rw [runs]
      split
      · obtain ⟨hp, hl⟩ := desc_shape b [a] xs
        exact ⟨hp.trans ((List.Perm.swap a b []).append_right xs), by simp; omega⟩
      · obtain ⟨hp, hl⟩ := asc_shape b (a :: ·) xs [a] (fun _ => rfl)
        exact ⟨hp, by simp; omega⟩
  termination_by 2 * xs.length

  theorem asc_shape (a : α) (dl : List α → List α) (xs pre : List α)
      (h : IsDList dl pre) :
      (asc a dl xs).flatten.Perm (pre ++ a :: xs) ∧ (asc a dl xs).length ≤ 1 + xs.length := by
    match xs with
    | [] => simp [asc, h [] , h [a]]
    | b :: bs =>
      rw [asc]
      split
      · obtain ⟨hp, hl⟩ := runs_shape (b :: bs)
        constructor
        · rw [List.flatten_cons, h [a], List.append_assoc, List.singleton_append]
          simpa only [List.append_assoc, List.singleton_append] using hp.append_left (pre ++ [a])
        · simp only [List.length_cons] at *
          omega
      · obtain ⟨hp, hl⟩ := asc_shape b (dl ∘ (a :: ·)) bs (pre ++ [a]) (dlist_extend h a)
        exact ⟨by simpa only [List.append_assoc, List.singleton_append] using hp,
          by simp; omega⟩
  termination_by 2 * xs.length + 1

  theorem desc_shape (a : α) (acc xs : List α) :
      (desc a acc xs).flatten.Perm ((a :: acc) ++ xs) ∧ (desc a acc xs).length ≤ 1 + xs.length := by
    match xs with
    | [] => simp [desc]
    | b :: bs =>
      rw [desc]
      split
      · obtain ⟨hp, hl⟩ := desc_shape b (a :: acc) bs
        exact ⟨hp.trans (List.perm_middle (a := b) (l₁ := a :: acc) (l₂ := bs)).symm,
          by simp; omega⟩
      · obtain ⟨hp, hl⟩ := runs_shape (b :: bs)
        exact ⟨hp.append_left (a :: acc), by simp only [List.length_cons] at *; omega⟩
  termination_by 2 * xs.length + 1
end

private theorem asc_extend_sorted {a b : α} {pre : List α}
    (hs : List.Pairwise (· ≤ ·) (pre ++ [a])) (hab : a ≤ b) :
    List.Pairwise (· ≤ ·) ((pre ++ [a]) ++ [b]) := by
  refine List.pairwise_append.mpr ⟨hs, by simp, ?_⟩
  intro x hx y hy
  have hy' : y = b := by simpa using hy
  subst y
  rcases List.mem_append.mp hx with hx | hx
  · have hxa := (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    exact le_trans hxa hab
  · have hx' : x = a := by simpa using hx
    simpa [hx'] using hab

private theorem desc_extend_sorted {a b : α} {acc : List α}
    (hs : List.Pairwise (· ≤ ·) (a :: acc)) (hba : b ≤ a) :
    List.Pairwise (· ≤ ·) (b :: a :: acc) := by
  refine List.pairwise_cons.mpr ⟨?_, hs⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hba
  · exact le_trans hba ((List.pairwise_cons.mp hs).1 _ hx)

mutual
  theorem runs_sorted (xs : List α) :
      ∀ ys ∈ runs xs, List.Pairwise (· ≤ ·) ys := by
    match xs with
    | [] => simp [runs]
    | [a] => simp [runs]
    | a :: b :: xs =>
      rw [runs]
      split
      · rename_i h
        exact desc_sorted b [a] xs (desc_extend_sorted (by simp) (le_of_lt h))
      · rename_i h
        exact asc_sorted b (a :: ·) xs [a] (fun _ => rfl)
          (asc_extend_sorted (pre := []) (by simp) (le_of_not_gt h))
  termination_by 2 * xs.length

  theorem asc_sorted (a : α) (dl : List α → List α) (xs pre : List α)
      (hd : IsDList dl pre) (hs : List.Pairwise (· ≤ ·) (pre ++ [a])) :
      ∀ ys ∈ asc a dl xs, List.Pairwise (· ≤ ·) ys := by
    match xs with
    | [] => simpa [asc, hd [a]] using hs
    | b :: bs =>
      rw [asc]
      split
      · intro ys hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simpa only [hd [a]] using hs
        · exact runs_sorted (b :: bs) ys hy
      · rename_i h
        exact asc_sorted b (dl ∘ (a :: ·)) bs (pre ++ [a]) (dlist_extend hd a)
          (asc_extend_sorted hs (le_of_not_gt h))
  termination_by 2 * xs.length + 1

  theorem desc_sorted (a : α) (acc xs : List α)
      (hs : List.Pairwise (· ≤ ·) (a :: acc)) :
      ∀ ys ∈ desc a acc xs, List.Pairwise (· ≤ ·) ys := by
    match xs with
    | [] => simpa [desc] using hs
    | b :: bs =>
      rw [desc]
      split
      · rename_i h
        exact desc_sorted b (a :: acc) bs (desc_extend_sorted hs (le_of_lt h))
      · intro ys hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hs
        · exact runs_sorted (b :: bs) ys hy
  termination_by 2 * xs.length + 1
end

mutual
  theorem Cruns_le (xs : List α) : Cruns xs ≤ xs.length - 1 := by
    match xs with
    | [] => simp [Cruns]
    | [a] => simp [Cruns]
    | a :: b :: xs =>
      rw [Cruns]
      split
      · have hb := Cdesc_le b xs
        simp only [List.length_cons]
        omega
      · have hb := Casc_le b xs
        simp only [List.length_cons]
        omega
  termination_by 2 * xs.length

  theorem Casc_le (a : α) (xs : List α) : Casc a xs ≤ xs.length := by
    match xs with
    | [] => simp [Casc]
    | b :: bs =>
      rw [Casc]
      split
      · have hb := Cruns_le (b :: bs)
        simp only [List.length_cons] at *
        omega
      · have hb := Casc_le b bs
        simp only [List.length_cons]
        omega
  termination_by 2 * xs.length + 1

  theorem Cdesc_le (a : α) (xs : List α) : Cdesc a xs ≤ xs.length := by
    match xs with
    | [] => simp [Cdesc]
    | b :: bs =>
      rw [Cdesc]
      split
      · have hb := Cdesc_le b bs
        simp only [List.length_cons]
        omega
      · have hb := Cruns_le (b :: bs)
        simp only [List.length_cons] at *
        omega
  termination_by 2 * xs.length + 1
end

theorem runs_flatten_length (xs : List α) : (runs xs).flatten.length = xs.length :=
  (runs_shape xs).1.length_eq

theorem asc_flatten_length (a : α) (dl : List α → List α) (xs pre : List α)
    (h : IsDList dl pre) :
    (asc a dl xs).flatten.length = 1 + (dl []).length + xs.length := by
  have hp := (asc_shape a dl xs pre h).1.length_eq
  rw [h [], List.append_nil]
  simp only [List.length_append, List.length_cons] at hp
  omega

theorem desc_flatten_length (a : α) (acc xs : List α) :
    (desc a acc xs).flatten.length = 1 + acc.length + xs.length := by
  have hp := (desc_shape a acc xs).1.length_eq
  simp only [List.length_append, List.length_cons] at hp
  omega

/-- An already ascending suffix stays in its current run. -/
theorem asc_of_sorted (a : α) (dl : List α → List α) (xs : List α)
    (h : (a :: xs).Pairwise (· ≤ ·)) : asc a dl xs = [dl (a :: xs)] := by
  match xs with
  | [] => rw [asc]
  | b :: bs =>
    have hab := (List.pairwise_cons.mp h).1 b (by simp)
    rw [asc, if_neg (not_lt_of_ge hab)]
    exact asc_of_sorted b (dl ∘ (a :: ·)) bs (List.pairwise_cons.mp h).2
termination_by xs.length

theorem runs_of_sorted (a : α) (xs : List α)
    (h : (a :: xs).Pairwise (· ≤ ·)) : runs (a :: xs) = [a :: xs] := by
  cases xs with
  | nil => rw [runs]
  | cons b bs =>
    have hab := (List.pairwise_cons.mp h).1 b (by simp)
    rw [runs, if_neg (not_lt_of_ge hab)]
    exact asc_of_sorted b (a :: ·) bs (List.pairwise_cons.mp h).2

theorem Casc_of_sorted (a : α) (xs : List α) (h : (a :: xs).Pairwise (· ≤ ·)) :
    Casc a xs = xs.length := by
  match xs with
  | [] => rw [Casc]; rfl
  | b :: bs =>
    have hab := (List.pairwise_cons.mp h).1 b (by simp)
    rw [Casc, if_neg (not_lt_of_ge hab), Casc_of_sorted b bs (List.pairwise_cons.mp h).2]
    simp [Nat.add_comm]
termination_by xs.length

theorem Cruns_of_sorted (xs : List α) (h : xs.Pairwise (· ≤ ·)) :
    Cruns xs = xs.length - 1 := by
  match xs with
  | [] => simp [Cruns]
  | [a] => simp [Cruns]
  | a :: b :: xs =>
    have hab := (List.pairwise_cons.mp h).1 b (by simp)
    rw [Cruns, if_neg (not_lt_of_ge hab), Casc_of_sorted b xs (List.pairwise_cons.mp h).2]
    simp [Nat.add_comm]

omit [LinearOrder α] in
theorem isDList_iff_append (dl : List α → List α) :
    IsDList dl (dl []) ↔ ∀ xs ys, dl (xs ++ ys) = dl xs ++ ys := by
  constructor
  · intro hd xs ys
    rw [hd (xs ++ ys), hd xs, List.append_assoc]
  · intro h ys
    simpa using h [] ys

theorem asc_flatten_multiset (a : α) (dl : List α → List α) (xs : List α)
    (h : ∀ l r, dl (l ++ r) = dl l ++ r) :
    ((asc a dl xs).flatten : Multiset α) = {a} + (dl [] : Multiset α) + (xs : Multiset α) := by
  rw [Multiset.coe_eq_coe.mpr (asc_shape a dl xs (dl []) ((isDList_iff_append dl).mpr h)).1]
  have ha : ({a} : Multiset α) = ([a] : List α) := rfl
  rw [ha, add_comm (([a] : List α) : Multiset α), Multiset.coe_add, Multiset.coe_add]
  simp [List.append_assoc]

theorem desc_flatten_multiset (a : α) (acc xs : List α) :
    ((desc a acc xs).flatten : Multiset α) = {a} + (acc : Multiset α) + (xs : Multiset α) := by
  rw [Multiset.coe_eq_coe.mpr (desc_shape a acc xs).1]
  have ha : ({a} : Multiset α) = ([a] : List α) := rfl
  rw [ha, Multiset.coe_add, Multiset.coe_add]
  rfl

theorem runs_flatten_multiset (xs : List α) :
    ((runs xs).flatten : Multiset α) = (xs : Multiset α) :=
  Multiset.coe_eq_coe.mpr (runs_shape xs).1

/-- Natural merge sort merges the maximal ascending and strictly descending runs. -/
def nmsort (xs : List α) : List α := mergeAll (runs xs)

def Cnmsort (xs : List α) : Nat := Cruns xs + CmergeAll (runs xs)

theorem nmsort_perm (xs : List α) : (nmsort xs).Perm xs :=
  (mergeAll_perm (runs xs)).trans (runs_shape xs).1

theorem nmsort_multiset (xs : List α) : (nmsort xs : Multiset α) = (xs : Multiset α) :=
  Multiset.coe_eq_coe.mpr (nmsort_perm xs)

theorem nmsort_sorted (xs : List α) : (nmsort xs).Pairwise (· ≤ ·) :=
  mergeAll_sorted (runs xs) (runs_sorted xs)

/-- Combining the run detection bound and the bound for repeated pairwise merging. -/
theorem Cnmsort_le_sharp (xs : List α) :
    Cnmsort xs ≤ xs.length - 1 + xs.length * ceilLog2 xs.length := by
  have hm := CmergeAll_le (runs xs)
  rw [runs_flatten_length] at hm
  have hlog := Nat.mul_le_mul_left xs.length (ceilLog2_mono (runs_shape xs).2)
  exact Nat.add_le_add (Cruns_le xs) (le_trans hm hlog)

/-- Lemma 2.8, in the chapter's stated form. -/
theorem Cnmsort_le (xs : List α) :
    Cnmsort xs ≤ xs.length + xs.length * ceilLog2 xs.length :=
  le_trans (Cnmsort_le_sharp xs) (Nat.add_le_add_right (Nat.sub_le _ _) _)

theorem Cnmsort_of_sorted (xs : List α) (h : xs.Pairwise (· ≤ ·)) :
    Cnmsort xs = xs.length - 1 := by
  rw [Cnmsort, Cruns_of_sorted xs h]
  cases xs with
  | nil => rw [runs, CmergeAll, Nat.add_zero]
  | cons a xs => rw [runs_of_sorted a xs h, CmergeAll, Nat.add_zero]

end FunctionalDataStructures.Sorting
