import DynamicProgramming.LIS

namespace CLRS.DynamicProgramming.LIS

def scan (cut : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (i,0)
  | n+1, i =>
    if cut i then
      let out := scan cut n (i+1)
      (out.1,out.2+1)
    else (i,1)

def linearBound (cut : ℕ → Bool) (n : ℕ) := scan cut n 0

theorem scan_spec (cut : ℕ → Bool) (fuel i : ℕ)
    (mono : ∀ a b, a ≤ b → b < i+fuel → cut b = true → cut a = true)
    (pre : ∀ j < i, cut j = true) :
    i ≤ (scan cut fuel i).1 ∧ (scan cut fuel i).1 ≤ i+fuel ∧ (scan cut fuel i).2 ≤ fuel ∧
      (∀ j < (scan cut fuel i).1, cut j = true) ∧
      (∀ j, (scan cut fuel i).1 ≤ j → j < i+fuel → cut j = false) := by
  induction fuel generalizing i with
  | zero =>
    simp only [scan, Nat.add_zero, le_refl, true_and]
    exact ⟨pre, by omega⟩
  | succ n ih =>
    rw [scan]
    split
    · rename_i h
      obtain ⟨lo,hi,work,first,last⟩ := ih (i+1) (fun u v uv vhi hv => mono _ _ uv (by omega) hv)
        (fun j hj => by
          by_cases e : j=i
          · simpa [e] using h
          · exact pre j (by omega))
      dsimp only
      exact ⟨by omega,by omega,by omega,first,fun j lo hi => last j lo (by omega)⟩
    · rename_i h
      refine ⟨le_rfl,by omega,by omega,pre,fun j lo hi => ?_⟩
      cases e : cut j with
      | false => rfl
      | true => exact (h (mono _ _ lo hi e)).elim

theorem linear_contract : SearchContract linearBound := by
  intro cut n sorted
  have h := scan_spec cut n 0 (by simpa using sorted) (by omega)
  exact ⟨by simpa using h.2.1,h.2.2.2.1,by simpa using h.2.2.2.2⟩

theorem linear_work (cut : ℕ → Bool) (n : ℕ) : (linearBound cut n).2 ≤ n := by
  unfold linearBound
  have aux (i : ℕ) : (scan cut n i).2 ≤ n := by
    induction n generalizing i with
    | zero => simp [scan]
    | succ n ih =>
      rw [scan]
      split
      · exact Nat.succ_le_succ (ih _)
      · omega
  exact aux _

variable {α : Type*} [LinearOrder α] [Inhabited α]
open scoped List

/-- Linear scan for the extension position, using the same linked
candidate witnesses as the binary-search implementation. -/
def quadratic (xs : List α) : List α × ℕ :=
  let t := build linearBound xs (#[] : Table α)
  (answer t.1,t.2)

theorem quadratic_optimal (xs : List α) :
    (quadratic xs).1.Pairwise (· < ·) ∧ (quadratic xs).1 <+ xs ∧
    ∀ z, z.Pairwise (· < ·) → z <+ xs → z.length ≤ (quadratic xs).1.length := by
  apply answer_optimal
  simpa using build_choice linearBound linear_contract xs [] #[] empty_choice

theorem quadratic_work (xs : List α) : (quadratic xs).2 ≤ xs.length * (xs.length+1) := by
  have bound := build_budget linearBound id (fun _ _ h => h) linear_work
    linear_contract xs [] (#[] : Table α) empty_choice
  simpa [quadratic] using bound

#eval binary ([2,8,1,7,9,3,7,7,2,6,8] : List Nat)
end CLRS.DynamicProgramming.LIS
