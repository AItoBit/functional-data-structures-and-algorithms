import OrderStats.ExercisesCut

/-! # Worst-case balanced quicksort (9.3-3)

A linear selector supplies the true median at each internal call.
The comparison charge is measured in units of one linear pass.
-/
namespace CLRS.OrderStats.Exercises
variable {α : Type*} [LinearOrder α]

def medianSort (sel : Selector α) (xs : List α) : List α × ℕ :=
  if h : 1 < xs.length then
    let r := xs.length/2
    let c := sel.cut xs r (by omega)
    have _h₁ := c.lowLength
    have _h₂ := c.highLength
    let l := medianSort sel c.low
    let u := medianSort sel c.high
    (l.1 ++ c.pivot :: u.1, l.2+u.2+xs.length)
  else (xs,0)
termination_by xs.length
decreasing_by all_goals first | rw [Cut.lowLength]; omega | rw [Cut.highLength]; omega

theorem medianSort_spec (sel : Selector α) (xs : List α) :
    (medianSort sel xs).1.Perm xs ∧ (medianSort sel xs).1.Pairwise (· ≤ ·) := by
  rw [medianSort]
  split
  · rename_i h
    let r := xs.length/2
    let c := sel.cut xs r (by omega)
    have h₁ := c.lowLength
    have h₂ := c.highLength
    obtain ⟨pl,ol⟩ := medianSort_spec sel c.low
    obtain ⟨pu,ou⟩ := medianSort_spec sel c.high
    refine ⟨(pl.append_cons c.pivot pu).trans c.perm,?_⟩
    rw [List.pairwise_append,List.pairwise_cons]
    have L : ∀ x ∈ (medianSort sel c.low).1, x ≤ c.pivot :=
      fun x hx => c.lowOrder x (pl.mem_iff.mp hx)
    have U : ∀ x ∈ (medianSort sel c.high).1, c.pivot ≤ x :=
      fun x hx => c.highOrder x (pu.mem_iff.mp hx)
    refine ⟨ol,⟨U,ou⟩,?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact L x hx
    · exact (L x hx).trans (U y hy)
  · rename_i h
    refine ⟨List.Perm.refl _,?_⟩
    cases xs with
    | nil => simp
    | cons x ys => cases ys <;> simp_all
termination_by xs.length
decreasing_by all_goals first | rw [Cut.lowLength]; omega | rw [Cut.highLength]; omega

theorem medianSort_bound (sel : Selector α) (xs : List α) :
    (medianSort sel xs).2 ≤ xs.length * Nat.log 2 xs.length := by
  rw [medianSort]
  split
  · rename_i h
    let r := xs.length/2
    let c := sel.cut xs r (by omega)
    have h₁ := c.lowLength
    have h₂ := c.highLength
    have ll := medianSort_bound sel c.low
    have uu := medianSort_bound sel c.high
    have hu : c.high.length ≤ r := by omega
    let d := Nat.log 2 r
    have v := Nat.log_of_one_lt_of_le (b:=2) (by decide) (by omega : 2 ≤ xs.length)
    change Nat.log 2 xs.length = d+1 at v
    rw [v,Nat.mul_add,Nat.mul_one]
    have el : (medianSort sel c.low).2 ≤ c.low.length*d := by
      exact ll.trans_eq (by rw [show Nat.log 2 c.low.length = d by rw [h₁]])
    have eu : (medianSort sel c.high).2 ≤ c.high.length*d :=
      uu.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right hu))
    change (medianSort sel c.low).2+(medianSort sel c.high).2+xs.length ≤ _
    have add := Nat.add_le_add el eu
    rw [← Nat.add_mul] at add
    have H := Nat.mul_le_mul_right d (show c.low.length+c.high.length ≤ xs.length by omega)
    omega
  · exact Nat.zero_le _
termination_by xs.length
decreasing_by all_goals first | rw [Cut.lowLength]; omega | rw [Cut.highLength]; omega

end CLRS.OrderStats.Exercises
