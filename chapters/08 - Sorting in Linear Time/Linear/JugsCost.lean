import Linear.JugsQuick
import Mathlib.Tactic.Linarith

namespace CLRS.Linear.Jugs
variable {R B : Type*}

theorem length_eq {rv : R → ℕ} {bv : B → ℕ} {rs : List R} {bs : List B}
    (h : Inputs rv bv rs bs) : rs.length = bs.length := by simpa using h.same.length_eq

theorem quick_upper {rv : R → ℕ} {bv : B → ℕ} (tape : ℕ → ℕ) (j : ℕ)
    (rs : List R) (bs : List B) (h : Inputs rv bv rs bs) :
    (quick (cross rv bv) tape j rs bs).2 ≤ rs.length^2 := by
  cases rs with
  | nil => simp [quick]
  | cons r rs =>
    rw [quick]
    let c := select r rs (tape j)
    let bl := split (fun b => (cross rv bv c.1 b).swap) bs
    obtain ⟨b,hb,hv,hl,hr,rp,bp⟩ := child_specs (input_perm_red h (select_perm r rs (tape j)))
    change bl.mid = [b] at hb
    change (match bl.mid with
      | [] => ([],bs.length)
      | b::_ =>
        let re := split (fun r => cross rv bv r b) c.2
        let l := quick (cross rv bv) tape (2*j) re.low bl.low
        let q := quick (cross rv bv) tape (2*j+1) re.high bl.high
        (l.1 ++ (c.1,b)::q.1, bs.length + c.2.length + l.2 + q.2)).2 ≤ _
    rw [hb]
    let re := split (fun r => cross rv bv r b) c.2
    have le : bs.length = rs.length+1 := (length_eq h).symm
    have s : c.2.length = rs.length := select_len r rs (tape j)
    have S := rp.length_eq
    simp only [List.length_append,List.length_cons] at S
    change re.low.length + (re.high.length + 1) = c.2.length + 1 at S
    have a : re.low.length ≤ rs.length := by omega
    have d : re.high.length ≤ rs.length := by omega
    have l := quick_upper tape (2*j) re.low bl.low hl
    have u := quick_upper tape (2*j+1) re.high bl.high hr
    change bs.length + c.2.length + (quick (cross rv bv) tape (2*j) re.low bl.low).2 +
      (quick (cross rv bv) tape (2*j+1) re.high bl.high).2 ≤ (rs.length+1)^2
    rw [le,s]
    refine le_trans (Nat.add_le_add (Nat.add_le_add_left l _) u) ?_
    have e : rs.length = re.low.length + re.high.length := by omega
    rw [e]
    nlinarith
termination_by rs.length
decreasing_by
  all_goals
    subst_vars
    first
    | change re.low.length < (r::rs).length; simp only [List.length_cons]; omega
    | change re.high.length < (r::rs).length; simp only [List.length_cons]; omega

theorem select_first (r : R) (rs : List R) : select r rs 0 = (r,rs) := by
  simp [select]

theorem split_red_first (r : ℕ) (rs : List ℕ) (h : ∀ a ∈ rs, r < a) :
    split (fun a => cross id id a r) rs = ⟨[],[],rs⟩ := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have e : cross id id x r = .gt := compare_gt_iff_gt.mpr (h x (by simp))
    rw [split,e,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem split_blue_first (r : ℕ) (rs : List ℕ) (h : ∀ a ∈ rs, r < a) :
    split (fun a => (cross id id r a).swap) (r::rs) = ⟨[],[r],rs⟩ := by
  have E : (cross id id r r).swap = .eq := by simp [cross,Ordering.swap]
  have F : split (fun a => (cross id id r a).swap) rs = ⟨[],[],rs⟩ := by
    induction rs with
    | nil => rfl
    | cons x xs ih =>
      have d : cross id id r x = .lt := compare_lt_iff_lt.mpr (h x (by simp))
      have e : (cross id id r x).swap = .gt := by rw [d]; rfl
      rw [split,e,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
  rw [split,E,F]

/-- At every step the first red and blue jugs match and are the least
capacities. One recursive side is empty and the other loses one pair. -/
theorem increasing_worst (xs : List ℕ) (h : xs.Pairwise (· < ·)) (j : ℕ) :
    (quick (cross id id) (fun _ => 0) j xs xs).2 = xs.length^2 := by
  induction xs generalizing j with
  | nil => simp [quick]
  | cons r rs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    rw [quick]
    simp only [select_first, split_blue_first r rs h₁,split_red_first r rs h₁, List.length_cons]
    rw [ih h₂ (2*j+1)]
    rw [quick]
    nlinarith

theorem worst_witness (n : ℕ) :
    (quick (cross id id) (fun _ => 0) 1 (List.range n) (List.range n)).2 = n^2 := by
  rw [increasing_worst _ List.pairwise_lt_range,List.length_range]

end CLRS.Linear.Jugs
