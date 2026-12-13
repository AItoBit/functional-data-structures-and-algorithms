import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

namespace CLRS.ApproximationAlgorithms.BinPacking

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def place (x : R) : List (List R) → List (List R)
  | [] => [[x]]
  | b::bs =>
      if x+b.sum ≤ 1 then (x::b)::bs else b :: place x bs

def firstFit (items : List R) : List (List R) := items.foldl (fun bins x => place x bins) []

def Packing (items : List R) (bins : List (List R)) : Prop :=
  bins.flatten.Perm items ∧ ∀ b ∈ bins, b.sum ≤ 1

/-- Feasibility and the stronger form of the half-full invariant:
every pair of bins has combined load strictly above one. -/
def Good (bins : List (List R)) : Prop :=
  (∀ b ∈ bins, 0 < b.sum ∧ b.sum ≤ 1) ∧
  bins.Pairwise (fun a b => 1 < a.sum+b.sum)

theorem place_perm (x : R) (bins : List (List R)) :
    (place x bins).flatten.Perm (x::bins.flatten) := by
  induction bins with
  | nil => simp [place]
  | cons b bs ih =>
    rw [place]
    split
    · simp
    · exact (ih.append_left b).trans List.perm_middle

theorem place_new_or_bigger (x : R) (bins : List (List R)) {b : List R}
    (h : b ∈ place x bins) :
    b = [x] ∨ ∃ a ∈ bins, b=a ∨ b=x::a := by
  induction bins with
  | nil =>
    simp [place] at h
    exact Or.inl h
  | cons a rest ih =>
    unfold place at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr ⟨a,by simp,Or.inr h⟩
      · exact Or.inr ⟨b,by simp [h],Or.inl rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨b,by simp,Or.inl rfl⟩
      · exact (ih h).imp id (fun ⟨z,hz,eq⟩ => ⟨z,List.mem_cons_of_mem _ hz,eq⟩)

theorem place_good (x : R) (hx : 0 < x ∧ x ≤ 1) (bins : List (List R)) (h : Good bins) :
    Good (place x bins) := by
  induction bins with
  | nil => simp [place,Good,hx]
  | cons a rest ih =>
    obtain ⟨loads,pairs⟩ := h
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
    have qa := loads a (by simp)
    rw [place]
    split
    · rename_i fits
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tail⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hr
        · simp only [List.sum_cons]
          exact ⟨add_pos hx.1 qa.1,fits⟩
        · exact loads b (List.mem_cons_of_mem _ hr)
      · intro b hb
        have bnd := head b hb
        simp only [List.sum_cons]
        linarith [hx.1]
    · rename_i exceeds
      have sub : Good rest := ⟨fun b hb => loads b (List.mem_cons_of_mem _ hb),tail⟩
      have after := ih sub
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,after.2⟩⟩
      · intro b hb
        exact (List.mem_cons.mp hb).elim (fun eq => eq.symm ▸ qa) (after.1 b)
      · intro b hb
        rcases place_new_or_bigger x rest hb with rfl | ⟨old,mem,rfl | rfl⟩
        · simp only [List.sum_cons,List.sum_nil,add_zero]
          have e := lt_of_not_ge exceeds
          linarith
        · exact head _ mem
        · have e := head old mem
          simp only [List.sum_cons]
          linarith [hx.1]

theorem fold_perm (items : List R) (bins : List (List R)) :
    ((items.foldl (fun bins x => place x bins) bins).flatten).Perm (items.reverse ++ bins.flatten) := by
  induction items generalizing bins with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.reverse_cons,List.append_assoc]
    exact (ih (place x bins)).trans ((place_perm x bins).append_left xs.reverse)

theorem fold_good (items : List R) (bins : List (List R)) (h : Good bins)
    (sizes : ∀ x ∈ items, 0 < x ∧ x ≤ 1) :
    Good (items.foldl (fun bins x => place x bins) bins) := by
  induction items generalizing bins with
  | nil => exact h
  | cons x xs ih =>
    exact ih _ (place_good x (sizes x (by simp)) bins h)
      (fun a ha => sizes a (List.mem_cons_of_mem _ ha))

theorem firstFit_correct (items : List R) (sizes : ∀ x ∈ items, 0 < x ∧ x ≤ 1) :
    Packing items (firstFit items) ∧ Good (firstFit items) := by
  have g : Good (firstFit items) := fold_good items [] (by simp [Good]) sizes
  have perm : (firstFit items).flatten.Perm items := by
    have h := fold_perm items []
    simpa [firstFit] using h.trans (by simp)
  exact ⟨⟨perm,fun b hb => (g.1 b hb).2⟩,g⟩

theorem packing_lower {items : List R} {bins : List (List R)} (hp : Packing items bins) :
    items.sum ≤ (bins.length : R) := by
  rw [← hp.1.sum_eq]
  have h := hp.2
  clear hp
  induction bins with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons,List.sum_append,List.length_cons,Nat.cast_succ]
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    linarith [h b (by simp)]

theorem no_two_under_half {bins : List (List R)} (good : Good bins) :
    (bins.filter (fun b => 2*b.sum < 1)).length ≤ 1 := by
  have pair := good.2
  induction bins with
  | nil => simp
  | cons b bs ih =>
    have tail : Good bs := ⟨fun x hx => good.1 x (List.mem_cons_of_mem _ hx),
      (List.pairwise_cons.mp pair).2⟩
    have bnd := ih tail tail.2
    rw [List.filter_cons]
    split
    · rename_i h
      have hb : 2*b.sum < 1 := of_decide_eq_true h
      have emp : bs.filter (fun a => 2*a.sum < 1) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨mem,small⟩ := List.mem_filter.mp ha
        have ha' : 2*a.sum < 1 := of_decide_eq_true small
        have qa := (List.pairwise_cons.mp pair).1 a mem
        linarith
      rw [emp]
      simp
    · exact bnd

theorem length_lt_load {bins : List (List R)} (good : Good bins) :
    (bins.length : R) < 2*bins.flatten.sum+1 := by
  match bins with
  | [] => simp
  | [b] =>
    simp only [List.length_cons,List.length_nil,zero_add,Nat.cast_one,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    have h := (good.1 b (by simp)).1
    norm_cast
    linarith
  | b::c::bs =>
    have pair := List.pairwise_cons.mp good.2
    have pos := pair.1 c (by simp)
    have tail : Good bs :=
      ⟨fun a ha => good.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)),
        (List.pairwise_cons.mp pair.2).2⟩
    have bnd := length_lt_load tail
    simp only [List.length_cons,Nat.cast_succ,List.flatten_cons,List.sum_append]
    linarith
termination_by bins.length

theorem firstFit_two_approx (items : List R) (sizes : ∀ x ∈ items, 0 < x ∧ x ≤ 1)
    (bins : List (List R)) (hp : Packing items bins) :
    Packing items (firstFit items) ∧ (firstFit items).length ≤ 2*bins.length := by
  obtain ⟨pack,g⟩ := firstFit_correct items sizes
  refine ⟨pack,?_⟩
  have upper := length_lt_load g
  rw [pack.1.sum_eq] at upper
  have lower := packing_lower hp
  have lt : ((firstFit items).length : R) < ((2*bins.length+1 : ℕ) : R) := by
    push_cast
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

theorem packing_ceil [FloorRing R] {items : List R} {bins : List (List R)}
    (hp : Packing items bins) :
    Int.ceil items.sum ≤ bins.length :=
  Int.ceil_le.mpr (by simpa using packing_lower hp)

theorem firstFit_ceil [FloorRing R] (items : List R)
    (sizes : ∀ x ∈ items, 0 < x ∧ x ≤ 1) :
    ((firstFit items).length : ℤ) ≤ Int.ceil (2*items.sum) := by
  obtain ⟨pack,g⟩ := firstFit_correct items sizes
  have upper := length_lt_load g
  rw [pack.1.sum_eq] at upper
  have low : 2*items.sum ≤ (Int.ceil (2*items.sum) : R) := Int.le_ceil _
  have lt : ((firstFit items).length : R) < ((Int.ceil (2*items.sum)+1 : ℤ) : R) := by
    push_cast
    linarith
  have exact' : ((firstFit items).length : ℤ) < Int.ceil (2*items.sum)+1 := by exact_mod_cast lt
  omega

end CLRS.ApproximationAlgorithms.BinPacking
