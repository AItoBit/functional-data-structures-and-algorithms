import Mathlib.Order.MinMax
import Mathlib.Data.List.Basic

/-! # Minimum, maximum and paired extrema -/
namespace CLRS.OrderStats.Extrema
variable {α : Type*} [LinearOrder α]

/-- A fold with exactly one comparison per subsequent entry. -/
def minimum (a : α) : List α → α × ℕ
  | [] => (a,0)
  | b::bs =>
    let z := minimum (min a b) bs
    (z.1,z.2+1)

theorem minimum_spec (a : α) (xs : List α) :
    (minimum a xs).1 ∈ a::xs ∧
      (∀ y ∈ a::xs, (minimum a xs).1 ≤ y) ∧ (minimum a xs).2 = xs.length := by
  induction xs generalizing a with
  | nil => simp [minimum]
  | cons b bs ih =>
    obtain ⟨hm,hl,hc⟩ := ih (min a b)
    refine ⟨?_,?_,by simp [minimum,hc]⟩
    · rcases List.mem_cons.mp hm with e|e
      · change (minimum (min a b) bs).1 ∈ a::b::bs
        rw [e]
        rcases le_total a b with h|h
        · simp [min_eq_left h]
        · simp [min_eq_right h]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (hl (min y b) (by simp)).trans (min_le_left _ _)
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (hl (min a y) (by simp)).trans (min_le_right _ _)
      · exact hl _ (List.mem_cons_of_mem _ hy)

def maximum (a : α) (xs : List α) := @minimum αᵒᵈ _ a xs

theorem maximum_spec (a : α) (xs : List α) :
    (maximum a xs).1 ∈ a::xs ∧ (∀ y ∈ a::xs, y ≤ (maximum a xs).1) ∧
      (maximum a xs).2 = xs.length :=
  @minimum_spec αᵒᵈ _ a xs

def comparePair (a b : α) : α × α := if a ≤ b then (a,b) else (b,a)

theorem pair_spec (a b : α) :
    (comparePair a b).1 = min a b ∧ (comparePair a b).2 = max a b := by
  unfold comparePair
  split
  · next h => simp [min_eq_left h,max_eq_right h]
  · next h =>
    have e := le_of_not_ge h
    simp [min_eq_right e,max_eq_left e]

/-- Recurse on the rest of the input, then process the first pair with
one internal comparison and two comparisons against the extrema. -/
def both : List α → Option (α × α × ℕ)
  | [] => none
  | [a] => some (a,a,0)
  | a::b::xs =>
    let p := comparePair a b
    match both xs with
    | none => some (p.1,p.2,1)
    | some (l,u,c) => some (min p.1 l,max p.2 u,c+3)

def cost (n : ℕ) := (3*n+1)/2-2

theorem cost_step {n : ℕ} (h : 0 < n) : cost (n+2) = cost n + 3 := by
  unfold cost
  omega

theorem both_spec (xs : List α) (hne : xs ≠ []) :
    ∃ l u, both xs = some (l,u,cost xs.length) ∧ l ∈ xs ∧ u ∈ xs ∧
      ∀ a ∈ xs, l ≤ a ∧ a ≤ u := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    cases xs with
    | nil =>
      exact ⟨a,a,by simp [both,cost],by simp,by simp,by simp⟩
    | cons b xs =>
      obtain ⟨hp,hq⟩ := pair_spec a b
      have m (x y : α) : min x y = x ∨ min x y = y := by
        rcases le_total x y with h|h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h)
      have M (x y : α) : max x y = x ∨ max x y = y := by
        rcases le_total x y with h|h
        · exact Or.inr (max_eq_right h)
        · exact Or.inl (max_eq_left h)
      cases xs with
      | nil =>
        refine ⟨min a b,max a b,by simp [both,hp,hq,cost],?_,?_,?_⟩
        · rcases m a b with e|e <;> simp [e]
        · rcases M a b with e|e <;> simp [e]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨min_le_left _ _,le_max_left _ _⟩
          · have e : x = b := by simpa using hx
            subst x
            exact ⟨min_le_right _ _,le_max_right _ _⟩
      | cons c cs =>
        obtain ⟨l,u,E,L,U,G⟩ := both_spec (c::cs) (by simp)
        refine ⟨min (min a b) l,max (max a b) u,?_,?_,?_,?_⟩
        · simp only [both, E, hp,hq,List.length_cons]
          rw [show cs.length+1+1+1 = (c::cs).length+2 by simp, cost_step (by simp)]
          rfl
        · rcases m (min a b) l with e|e
          · rcases m a b with f|f <;> rw [e,f] <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [e]; exact L))
        · rcases M (max a b) u with e|e
          · rcases M a b with f|f <;> rw [e,f] <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [e]; exact U))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨(min_le_left _ _).trans (min_le_left _ _),(le_max_left _ _).trans (le_max_left _ _)⟩
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨(min_le_left _ _).trans (min_le_right _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
          exact ⟨(min_le_right _ _).trans (G x hx).1,(G x hx).2.trans (le_max_right _ _)⟩
termination_by xs.length
decreasing_by subst_vars; simp

theorem cost_parity (k : ℕ) : cost (2*k) = 3*k-2 ∧ cost (2*k+1) = 3*k := by
  unfold cost
  omega

end CLRS.OrderStats.Extrema
