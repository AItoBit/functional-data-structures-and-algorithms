import Greedy.MatroidGreedy
import Mathlib.Data.List.Nodup

namespace CLRS.Greedy.Deadlines

open Finset
open FiniteMatroid (System)
variable [DecidableEq E] (d : E → ℕ)

def load (A : Finset E) (t : ℕ) := (A.filter (fun x => d x ≤ t)).card
def Independent (A : Finset E) : Prop := ∀ t, load d A t ≤ t

omit [DecidableEq E] in
theorem load_le_card (A : Finset E) (t : ℕ) : load d A t ≤ A.card :=
  card_le_card (filter_subset _ _)

omit [DecidableEq E] in
theorem load_mono {A B : Finset E} (h : A ⊆ B) (t : ℕ) : load d A t ≤ load d B t := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h hx,hd⟩

omit [DecidableEq E] in
theorem check_iff (A : Finset E) :
    (∀ t : Fin (A.card+1), load d A t ≤ t.val) ↔ Independent d A := by
  constructor
  · intro h t
    by_cases q : t < A.card+1
    · exact h ⟨t,q⟩
    · exact (load_le_card d A t).trans (by omega)
  · intro h t
    exact h t

instance decIndep (A : Finset E) : Decidable (Independent d A) :=
  decidable_of_bool ((List.finRange (A.card+1)).all (fun t => decide (load d A t ≤ t.val))) (by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]
    exact check_iff d A)

theorem insert_load_ge (A : Finset E) (x : E) (t : ℕ) (fresh : x ∉ A) (due : d x ≤ t) :
    load d (insert x A) t = load d A t + 1 := by
  have h : x ∉ A.filter (fun y => d y ≤ t) := fun z => fresh (mem_filter.mp z).1
  rw [load, filter_insert, if_pos due, card_insert_of_not_mem h]
  rfl

theorem insert_load_lt (A : Finset E) (x : E) (t : ℕ) (late : ¬ d x ≤ t) :
    load d (insert x A) t = load d A t := by
  rw [load, filter_insert, if_neg late]
  rfl

theorem exchange (A B : Finset E) (ha : Independent d A) (hb : Independent d B)
    (lt : A.card < B.card) : ∃ x ∈ B, x ∉ A ∧ Independent d (insert x A) := by
  let saturated := (range (A.card+1)).filter (fun t => load d A t = t)
  have nonempty : saturated.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by have := ha 0; omega⟩⟩
  let t := saturated.max' nonempty
  have st : load d A t = t := (mem_filter.mp (max'_mem saturated nonempty)).2
  have fresh : ∃ x ∈ B, x ∉ A ∧ t < d x := by
    by_contra! h
    have le : (B.filter (fun x => ¬ d x ≤ t)).card ≤ (A.filter (fun x => ¬ d x ≤ t)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      by_cases hm : x ∈ A
      · exact mem_filter.mpr ⟨hm,hd⟩
      · exact (hd (h x hx hm)).elim
    have c := filter_card_add_filter_neg_card_eq_card (s:=A) (fun x => d x ≤ t)
    have cc := filter_card_add_filter_neg_card_eq_card (s:=B) (fun x => d x ≤ t)
    have aft := hb t
    unfold load at st aft
    omega
  obtain ⟨x,hx,hfresh,hdt⟩ := fresh
  refine ⟨x,hx,hfresh,?_⟩
  intro j
  by_cases q : d x ≤ j
  · rw [insert_load_ge d _ _ _ hfresh q]
    have hn : load d A j ≠ j := by
      intro e
      have small : j < A.card+1 := by have := load_le_card d A j; omega
      have jm : j ∈ saturated := mem_filter.mpr ⟨mem_range.mpr small,e⟩
      have : j ≤ t := le_max' saturated _ jm
      omega
    have := ha j
    omega
  · rw [insert_load_lt d _ _ _ q]
    exact ha j

def system : System E where
  Indep := Independent d
  empty := by intro n; simp [load]
  mono h hi := fun t => (load_mono d h t).trans (hi t)
  exchange {A B} := exchange d A B

def early (p : E → ℕ) (xs : List E) :=
  @FiniteMatroid.greedy E _ (system d) (decIndep d) p xs

theorem early_optimal (p : E → ℕ) (xs : List E) (B : Finset E)
    (hb : Independent d B) (inside : B ⊆ xs.toFinset) :
    Independent d (early d p xs) ∧ early d p xs ⊆ xs.toFinset ∧
      (∑ x ∈ B, p x) ≤ ∑ x ∈ early d p xs, p x :=
  @FiniteMatroid.greedy_optimal E _ (system d) (decIndep d) p xs B hb inside

/-- Slot j finishes at one-based time j+1. -/
def OnTime (xs : List E) := ∀ i : Fin xs.length, i.val+1 ≤ d (xs.get i)

theorem onTime_independent (xs : List E) (h : OnTime d xs) :
    Independent d xs.toFinset := by
  intro t
  have small : xs.toFinset.filter (fun x => d x ≤ t) ⊆ (xs.take t).toFinset := by
    intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    have due := h ⟨i,hi⟩
    change i+1 ≤ d xs[i] at due
    rw [eq] at due
    have ti : i < t := by omega
    exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨i, by omega, eq⟩)
  refine (card_le_card small).trans ?_
  exact (List.toFinset_card_le _).trans (by simp)

theorem deadlineOrder_onTime (xs : List E) (nd : xs.Nodup)
    (ord : xs.Pairwise (fun a b => d a ≤ d b)) (h : Independent d xs.toFinset) :
    OnTime d xs := by
  intro i
  let t := d (xs.get i)
  have small : (xs.take (i.val+1)).toFinset ⊆ xs.toFinset.filter (fun x => d x ≤ t) := by
    intro x hx
    obtain ⟨j,hmin,eq⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hx)
    have hj : j < xs.length := lt_of_lt_of_le hmin (Nat.min_le_right ..)
    have hji : j < i.val+1 := lt_of_lt_of_le hmin (Nat.min_le_left ..)
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (eq ▸ List.getElem_mem hj),?_⟩
    rw [← eq]
    change d xs[j] ≤ d xs[i.val]
    by_cases e : j = i.val
    · subst j; exact le_rfl
    · exact List.pairwise_iff_getElem.mp ord j i.val hj i.isLt (by omega)
  have n := card_le_card small
  have c : (xs.take (i.val+1)).toFinset.card = i.val+1 := by
    rw [List.toFinset_card_of_nodup (nd.sublist (List.take_sublist _ _)), List.length_take,
      Nat.min_eq_left (by omega)]
  rw [c] at n
  exact n.trans (h t)

noncomputable def deadlineOrder (A : Finset E) : List E :=
  A.toList.mergeSort (fun a b => decide (d a ≤ d b))

theorem deadlineOrder_spec (A : Finset E) (h : Independent d A) :
    (deadlineOrder d A).toFinset = A ∧ (deadlineOrder d A).Nodup ∧ OnTime d (deadlineOrder d A) := by
  have p : (deadlineOrder d A).Perm A.toList := List.mergeSort_perm _ _
  have mem : (deadlineOrder d A).toFinset = A := by ext x; simpa using p.mem_iff
  have nd := p.nodup_iff.mpr (nodup_toList A)
  have o : (deadlineOrder d A).Pairwise (fun a b => d a ≤ d b) := by
    simpa [deadlineOrder] using List.sorted_mergeSort
      (le := fun (a b : E) => decide (d a ≤ d b))
      (fun a b c ab bc => decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
      (fun a b => by simpa using le_total (d a) (d b)) A.toList
  exact ⟨mem, nd, deadlineOrder_onTime d _ nd o (mem.symm ▸ h)⟩

theorem independent_iff_schedulable (A : Finset E) :
    Independent d A ↔ ∃ xs : List E, xs.toFinset = A ∧ xs.Nodup ∧ OnTime d xs := by
  constructor
  · intro h
    exact ⟨_, deadlineOrder_spec d A h⟩
  · rintro ⟨xs,rfl,nd,h⟩
    exact onTime_independent d xs h

def penalty (p : E → ℕ) (ground early : Finset E) :=
  ∑ x ∈ ground \ early, p x

theorem minimizes_penalty (p : E → ℕ) (xs : List E) (B : Finset E)
    (hb : Independent d B) (sub : B ⊆ xs.toFinset) :
    penalty p xs.toFinset (early d p xs) ≤ penalty p xs.toFinset B := by
  obtain ⟨ha,ss,h⟩ := early_optimal d p xs B hb sub
  have u := sum_sdiff (s₁:=early d p xs) (s₂:=xs.toFinset) (f:=p) ss
  have v := sum_sdiff (s₁:=B) (s₂:=xs.toFinset) (f:=p) sub
  unfold penalty
  omega

def figDeadline (i : Fin 7) := ([4,2,4,3,1,4,6] : List ℕ)[i] 
def figPenalty (i : Fin 7) := 80 - (70 - 10*i.val)

end CLRS.Greedy.Deadlines
