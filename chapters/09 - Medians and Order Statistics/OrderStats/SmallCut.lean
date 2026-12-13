import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic

/-! # Selection with a certified partition

The comparison algorithms below use a selector that also partitions its
input. The selected occurrence is distinguished even when keys tie. -/
namespace CLRS.OrderStats.Small

variable {α β : Type*} [LinearOrder β]

structure Cut (α : Type*) where
  low : List α
  pivot : α
  high : List α

def Cut.join (c : Cut α) : List α := c.low ++ c.pivot :: c.high

structure Cut.Valid (key : α → β) (i : ℕ) (xs : List α) (c : Cut α) : Prop where
  perm : c.join.Perm xs
  rank : c.low.length + 1 = i
  low_le : ∀ a ∈ c.low, key a ≤ key c.pivot
  high_ge : ∀ a ∈ c.high, key c.pivot ≤ key a

def ltKey (key : α → β) (v : β) (xs : List α) :=
  xs.filter fun x => decide (key x < v)
def eqKey (key : α → β) (v : β) (xs : List α) :=
  xs.filter fun x => decide (key x = v)
def gtKey (key : α → β) (v : β) (xs : List α) :=
  xs.filter fun x => decide (v < key x)
def leKey (key : α → β) (v : β) (xs : List α) :=
  xs.filter fun x => decide (key x ≤ v)

theorem split_perm (key : α → β) (v : β) (xs : List α) :
    (ltKey key v xs ++ eqKey key v xs ++ gtKey key v xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rcases lt_trichotomy (key x) v with h|h|h
    · simpa [ltKey,eqKey,gtKey,h,h.ne,not_lt.mpr h.le] using ih.cons x
    · have hp := List.perm_middle (a:=x) (l₁:=ltKey key v xs) (l₂:=eqKey key v xs ++ gtKey key v xs)
      simpa [ltKey,eqKey,gtKey,h,List.append_assoc] using hp.trans (by simpa only [List.append_assoc] using ih.cons x)
    · have hp := List.perm_middle (a:=x) (l₁:=ltKey key v xs ++ eqKey key v xs)
        (l₂:=gtKey key v xs)
      simpa [ltKey,eqKey,gtKey,h,h.ne',not_lt.mpr h.le] using hp.trans (by simpa only [List.append_assoc] using ih.cons x)

theorem split_le (key : α → β) (v : β) (xs : List α) :
    (ltKey key v xs ++ eqKey key v xs).Perm (leKey key v xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rcases lt_trichotomy (key x) v with h|h|h
    · simpa [ltKey,eqKey,leKey,h,h.ne,h.le] using ih.cons x
    · have hp := List.perm_middle (a:=x) (l₁:=ltKey key v xs) (l₂:=eqKey key v xs)
      simpa [ltKey,eqKey,leKey,h] using hp.trans (by simpa only [List.append_assoc] using ih.cons x)
    · simpa [ltKey,eqKey,leKey,h.ne',not_lt.mpr h.le,not_le.mpr h] using ih

/-- An equal-key block supplies exactly the required number of additional
records for the low side. -/
def fromKey (key : α → β) (i : ℕ) (xs : List α) (v : β) : Option (Cut α) :=
  let lo := ltKey key v xs
  let eq := eqKey key v xs
  let hi := gtKey key v xs
  let d := i - 1 - lo.length
  match eq.drop d with
  | [] => none
  | a :: as => some ⟨lo ++ eq.take d,a,as ++ hi⟩

theorem fromKey_valid (key : α → β) {i : ℕ} {xs : List α} {v : β}
    (h₁ : (ltKey key v xs).length < i) (h₂ : i ≤ (leKey key v xs).length) :
    ∃ c, fromKey key i xs v = some c ∧ c.Valid key i xs := by
  let lo := ltKey key v xs
  let eq := eqKey key v xs
  let hi := gtKey key v xs
  let d := i - 1 - lo.length
  have H := (split_le key v xs).length_eq
  rw [List.length_append] at H
  have hd : d < eq.length := by dsimp [d,lo,eq]; omega
  have he : 0 < (eq.drop d).length := by simp; omega
  cases h : eq.drop d with
  | nil => simp [h] at he
  | cons a as =>
    have reset : eq.take d ++ a::as = eq := by
      rw [← h,List.take_append_drop]
    refine ⟨⟨lo ++ eq.take d,a,as ++ hi⟩,?_,⟨?_,?_,?_,?_⟩⟩
    · change (match eq.drop d with | [] => none | a::as => some _) = _
      rw [h]
    · unfold Cut.join
      simp only [List.append_assoc,List.cons_append]
      have e : eq.take d ++ a :: (as ++ hi) = eq ++ hi := by
        rw [← List.cons_append,← List.append_assoc,reset]
      rw [e,← List.append_assoc]
      exact split_perm key v xs
    · simp only [List.length_append,List.length_take]
      change lo.length + min d eq.length + 1 = i
      rw [min_eq_left hd.le]
      dsimp [d,lo]
      omega
    · have ma : a ∈ eq :=
        List.mem_of_mem_drop (l:=eq) (i:=d) (by simp [h])
      have ea : key a = v := of_decide_eq_true (List.mem_filter.mp ma).2
      intro b hb
      rcases List.mem_append.mp hb with hb|hb
      · rw [ea]
        exact (show key b < v from of_decide_eq_true (List.mem_filter.mp hb).2).le
      · have mb := List.mem_of_mem_take hb
        rw [ea,of_decide_eq_true (List.mem_filter.mp mb).2]
    · have ma : a ∈ eq :=
        List.mem_of_mem_drop (l:=eq) (i:=d) (by simp [h])
      have ea : key a = v := of_decide_eq_true (List.mem_filter.mp ma).2
      intro b hb
      rcases List.mem_append.mp hb with hb|hb
      · have mb : b ∈ eq := List.mem_of_mem_drop (l:=eq) (i:=d)
          (by rw [h]; exact List.mem_cons_of_mem _ hb)
        rw [ea,of_decide_eq_true (List.mem_filter.mp mb).2]
      · rw [ea]
        exact (show v < key b from of_decide_eq_true (List.mem_filter.mp hb).2).le

/-- Reusing the selected key and partitioning around it yields a valid cut. -/
def keyOracle (key : α → β) (choose : List β → ℕ → Option β)
    (xs : List α) (i : ℕ) : Option (Cut α) :=
  (choose (xs.map key) (i-1)).bind (fromKey key i xs)

theorem keyOracle_valid (key : α → β) (choose : List β → ℕ → Option β)
    (chosen : ∀ xs j, j < xs.length → ∃ v, choose xs j = some v ∧
      (xs.filter fun x => decide (x < v)).length ≤ j ∧
      j < (xs.filter fun x => decide (x ≤ v)).length)
    {xs : List α} {i : ℕ} (hi : 0 < i) (hl : i ≤ xs.length) :
    ∃ c, keyOracle key choose xs i = some c ∧ c.Valid key i xs := by
  obtain ⟨v,e,a,b⟩ := chosen (xs.map key) (i-1) (by simp; omega)
  rw [List.filter_map, List.length_map] at a b
  obtain ⟨c,hC,h⟩ := fromKey_valid key (i:=i) (xs:=xs) (v:=v) (by unfold ltKey; simpa [Function.comp_def] using (show (List.filter ((fun x => decide (x < v)) ∘ key) xs).length < i by omega))
    (by unfold leKey; simpa [Function.comp_def] using (show i ≤ (List.filter ((fun x => decide (x ≤ v)) ∘ key) xs).length by omega))
  exact ⟨c,by simp [keyOracle,e,hC],h⟩

end CLRS.OrderStats.Small
