import Linear.JugsCost
import Linear.JugsExpectation
import Mathlib.Data.Fin.Tuple.Sort

/-! # Fresh uniform pivots in the actual jug algorithm -/
namespace CLRS.Linear.Jugs
open Finset
variable {R B : Type*}

def smaller (rv : R → ℕ) (rs : List R) (x : ℕ) :=
  (rs.filter fun r => decide (rv r < x)).length

theorem smaller_mono (rv : R → ℕ) (rs : List R) {x y : ℕ} (h : x ≤ y) :
    smaller rv rs x ≤ smaller rv rs y := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have H : rv r < x → rv r < y := fun a => a.trans_le h
    by_cases X : rv r < x <;> by_cases Y : rv r < y
    · simpa [smaller,X,Y] using Nat.succ_le_succ ih
    · exact (Y (H X)).elim
    · simpa [smaller,X,Y] using ih.trans (Nat.le_succ _)
    · simpa [smaller,X,Y] using ih

theorem smaller_strict (rv : R → ℕ) (rs : List R) {r : R} {y : ℕ}
    (m : r ∈ rs) (h : rv r < y) : smaller rv rs (rv r) < smaller rv rs y := by
  induction rs with
  | nil => simp at m
  | cons a rs ih =>
    rcases List.mem_cons.mp m with e|e
    · subst a
      simpa [smaller,h] using Nat.lt_succ_of_le (smaller_mono rv rs h.le)
    · have h' := ih e
      have H : rv a < rv r → rv a < y := fun b => b.trans h
      by_cases X : rv a < rv r <;> by_cases Y : rv a < y
      · simpa [smaller,X,Y] using Nat.succ_lt_succ h'
      · exact (Y (H X)).elim
      · simpa [smaller,X,Y] using h'.trans (Nat.lt_succ_self _)
      · simpa [smaller,X,Y] using h'

theorem smaller_perm {rv : R → ℕ} {a b : List R} (h : a.Perm b) (x : ℕ) :
    smaller rv a x = smaller rv b x := (h.filter _).length_eq

theorem select_index (r : R) (rs : List R) (i : Fin ((r::rs).length)) :
    (select r rs i).1 = (r::rs).get i := by
  change (r::rs)[i.val % (r::rs).length]?.getD r = _
  rw [Nat.mod_eq_of_lt i.isLt,List.getElem?_eq_getElem i.isLt]
  rfl

def rankSelect (rv : R → ℕ) (r : R) (rs : List R) (i : Fin ((r::rs).length)) :
    Fin ((r::rs).length) :=
  ⟨smaller rv (r::rs) (rv (select r rs i).1), by
    rw [← smaller_perm (select_perm r rs i)]
    simp only [smaller,List.filter_cons,lt_self_iff_false,decide_false,Bool.false_eq_true,if_false]
    have K := List.length_filter_le (fun a => decide (rv a < rv (select r rs i).1)) (select r rs i).2
    rw [select_len] at K
    exact Nat.lt_succ_of_le K⟩

theorem rank_select_injective {rv : R → ℕ} {r : R} {rs : List R}
    (h : ((r::rs).map rv).Nodup) : Function.Injective (rankSelect rv r rs) := by
  intro i j e
  have E := congrArg Fin.val e
  change smaller rv (r::rs) (rv (select r rs i).1) =
    smaller rv (r::rs) (rv (select r rs j).1) at E
  rw [select_index,select_index] at E
  have h₁ : (r::rs).get i ∈ r::rs := List.mem_iff_get.mpr ⟨i,rfl⟩
  have h₂ : (r::rs).get j ∈ r::rs := List.mem_iff_get.mpr ⟨j,rfl⟩
  rcases lt_trichotomy (rv ((r::rs).get i)) (rv ((r::rs).get j)) with H|H|H
  · exact False.elim ((smaller_strict rv _ h₁ H).ne E)
  · apply Fin.ext
    have I := List.nodup_iff_injective_get.mp h
    let i' : Fin (((r::rs).map rv).length) := ⟨i.val,by simp⟩
    let j' : Fin (((r::rs).map rv).length) := ⟨j.val,by simp⟩
    have e' : ((r::rs).map rv).get i' = ((r::rs).map rv).get j' := by
      rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_map]
      exact H
    exact congrArg (fun q : Fin (((r::rs).map rv).length) => q.val) (I e')
  · exact False.elim ((smaller_strict rv _ h₂ H).ne' E)

noncomputable def rankEquiv {rv : R → ℕ} {r : R} {rs : List R}
    (h : ((r::rs).map rv).Nodup) : Equiv.Perm (Fin ((r::rs).length)) :=
  Equiv.ofBijective _ ⟨rank_select_injective h,
    Finite.surjective_of_injective (rank_select_injective h)⟩

theorem split_sizes {rv : R → ℕ} {bv : B → ℕ} {r : R} {rs : List R} {bs : List B}
    (h : Inputs rv bv (r::rs) bs) (i : Fin ((r::rs).length)) :
    let c := select r rs i
    let bl := split (fun b => (cross rv bv c.1 b).swap) bs
    ∃ b, bl.mid = [b] ∧
      let re := split (fun r => cross rv bv r b) c.2
      Inputs rv bv re.low bl.low ∧ Inputs rv bv re.high bl.high ∧
      re.low.length = (rankSelect rv r rs i).val ∧
      re.high.length = ((rankSelect rv r rs i).rev).val := by
  let c := select r rs i
  obtain ⟨b,hb,hv,hl,hr,rp,bp⟩ := child_specs (input_perm_red h (select_perm r rs i))
  refine ⟨b,hb,hl,hr,?_,?_⟩
  · rw [red_low]
    change smaller rv c.2 (bv b) = smaller rv (r::rs) (rv c.1)
    rw [← hv, ← smaller_perm (select_perm r rs i)]
    dsimp only [c] at *
    simp [smaller]
  · have S := rp.length_eq
    simp only [List.length_append,List.length_cons] at S
    have s := select_len r rs i
    have e : (split (fun r => cross rv bv r b) c.2).low.length = (rankSelect rv r rs i).val := by
      rw [red_low]
      change smaller rv c.2 (bv b) = smaller rv (r::rs) (rv c.1)
      rw [← hv, ← smaller_perm (select_perm r rs i)]
      dsimp only [c] at *
      simp [smaller]
    rw [Fin.val_rev]
    dsimp only [c] at e ⊢
    simp only [List.length_cons]
    omega


/-- Conditional expectation over all fresh, equally likely pivot
positions at each call of the cross-color procedure. -/
noncomputable def expected (test : R → B → Ordering) :
    (rs : List R) → List B → ℝ
  | [], _ => 0
  | r::rs, bs =>
    (∑ i : Fin ((r::rs).length),
      let c := select r rs i
      let bl := split (fun b => (test c.1 b).swap) bs
      match bl.mid with
      | [] => bs.length
      | b::_ =>
        let re := split (fun r => test r b) c.2
        (bs.length:ℝ) + c.2.length + expected test re.low bl.low + expected test re.high bl.high)
      / (r::rs).length
termination_by rs => rs.length
decreasing_by
  all_goals
    simp only [split_filters]
    have a := List.length_filter_le (fun z => test z b == .lt) c.2
    have d := List.length_filter_le (fun z => test z b == .gt) c.2
    have e : c.2.length = rs.length := select_len r rs i
    dsimp only [c] at *
    simp only [List.length_cons]
    omega

theorem expected_exact {rv : R → ℕ} {bv : B → ℕ} (rs : List R) (bs : List B)
    (h : Inputs rv bv rs bs) :
    expected (cross rv bv) rs bs = budget rs.length := by
  cases rs with
  | nil => simp [expected,budget_zero]
  | cons r rs =>
    rw [expected]
    let n := (r::rs).length
    let e := rankEquiv h.reds
    let f (i : Fin n) : ℝ := budget i.val + budget i.rev.val
    have eq (i : Fin n) :
        (let c := select r rs i
         let bl := split (fun b => (cross rv bv c.1 b).swap) bs
         match bl.mid with
         | [] => (bs.length:ℝ)
         | b::_ =>
           let re := split (fun r => cross rv bv r b) c.2
           (bs.length:ℝ) + c.2.length + expected (cross rv bv) re.low bl.low +
             expected (cross rv bv) re.high bl.high)
        = (2*(n:ℝ)-1) + f (e i) := by
      let c := select r rs i
      let bl := split (fun b => (cross rv bv c.1 b).swap) bs
      obtain ⟨b,hb,hl,hr,ll,lr⟩ := split_sizes h i
      change bl.mid = [b] at hb
      change (match bl.mid with
        | [] => (bs.length:ℝ)
        | b::_ =>
          let re := split (fun r => cross rv bv r b) c.2
          (bs.length:ℝ) + c.2.length + expected (cross rv bv) re.low bl.low +
            expected (cross rv bv) re.high bl.high) = _
      rw [hb]
      let re := split (fun r => cross rv bv r b) c.2
      have a : re.low.length ≤ rs.length := by
        rw [show re.low = _ from red_low rv bv b c.2, ← select_len r rs i]
        exact List.length_filter_le _ _
      have d : re.high.length ≤ rs.length := by
        rw [show re.high = _ from red_high rv bv b c.2, ← select_len r rs i]
        exact List.length_filter_le _ _
      change (bs.length:ℝ) + c.2.length + expected (cross rv bv) re.low bl.low +
        expected (cross rv bv) re.high bl.high = _
      rw [expected_exact re.low bl.low hl, expected_exact re.high bl.high hr, ll, lr,
        ← length_eq h, show c.2.length = rs.length from select_len r rs i]
      unfold f e rankEquiv
      change (n:ℝ) + rs.length + budget (rankSelect rv r rs i).val +
        budget (rankSelect rv r rs i).rev.val = (2*(n:ℝ)-1) +
          (budget (rankSelect rv r rs i).val + budget (rankSelect rv r rs i).rev.val)
      simp [n]
      ring
    simp_rw [eq]
    rw [sum_add_distrib, Equiv.sum_comp e f]
    unfold f
    rw [sum_add_distrib, show (∑ i : Fin n, budget i.rev.val) = ∑ i : Fin n, budget i.val
      from Equiv.sum_comp Fin.revPerm (fun i => budget i.val),
      Fin.sum_univ_eq_sum_range, budget_step (show 0 < n by simp [n])]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change ((n:ℝ)*(2*n-1) + (_ + _)) / n = _
    have N : (n:ℝ) ≠ 0 := by unfold n; simp only [List.length_cons,Nat.cast_succ]; positivity
    field_simp
    simp only [n,List.length_cons,Nat.add_comm 1 rs.length]
    ring
termination_by rs.length
decreasing_by
  all_goals
    subst_vars
    first
    | change re.low.length < (r::rs).length; simp only [List.length_cons]; omega
    | change re.high.length < (r::rs).length; simp only [List.length_cons]; omega


open Filter Asymptotics in
theorem expected_nlogn {rv : R → ℕ} {bv : B → ℕ}
    (rs : ℕ → List R) (bs : ℕ → List B)
    (h : ∀ n, Inputs rv bv (rs n) (bs n)) (len : ∀ n, (rs n).length = n) :
    (fun n => expected (cross rv bv) (rs n) (bs n)) =O[atTop]
      (fun n : ℕ => (n:ℝ)*Real.log n) := by
  have E (n : ℕ) : expected (cross rv bv) (rs n) (bs n) = budget n :=
    (expected_exact _ _ (h n)).trans (congrArg budget (len n))
  simp_rw [E]
  exact budget_log_upper

end CLRS.Linear.Jugs
