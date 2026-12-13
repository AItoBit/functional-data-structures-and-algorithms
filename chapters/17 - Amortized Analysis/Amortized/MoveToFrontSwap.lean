import Amortized.MoveToFront
namespace CLRS.Amortized.MoveToFront
variable {α : Type*} [DecidableEq α]

private theorem filter_single_of_mem (b : α) (l : List α) (nd : l.Nodup)
    (hb : b ∈ l) : l.filter (fun x => decide (x = b)) = [b] := by
  induction l with
  | nil => simp at hb
  | cons x l ih =>
    obtain ⟨hl, nl⟩ := List.nodup_cons.mp nd
    by_cases h : x = b
    · subst x
      have hf : l.filter (fun x => decide (x = b)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have hxb : x = b := by simpa using (List.mem_filter.mp hx).2
        exact hl (hxb ▸ (List.mem_filter.mp hx).1)
      simp [hf]
    · have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm h)
      simpa [h] using ih nl hbl

private theorem pins_second_absent (a b : α) (l : List α) (h : b ∉ l) :
    pairSum (pins a b) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ht : b ∉ l := fun he => h (List.mem_cons_of_mem _ he)
    have ez : l.map (pins a b x) = l.map (fun _ => (0:ℤ)) :=
      List.map_congr_left (fun y hy => by
        have hn : y ≠ b := fun he => ht (he ▸ hy)
        simp [pins, hn])
    simp only [pairSum,ez,sumZeros,ih ht, zero_add]

theorem pins_before (a b : α) (l : List α) (ne : a ≠ b) (nd : l.Nodup)
    (hb : b ∈ l) : pairSum (pins a b) l = if before a b l then 1 else 0 := by
  induction l with
  | nil => simp at hb
  | cons x l ih =>
    obtain ⟨hl, nl⟩ := List.nodup_cons.mp nd
    by_cases hxa : x = a
    · subst x
      have hb₀ : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      have uf := filter_single_of_mem b l nl hb₀
      have calcSum := indicator_sum l (fun x => decide (x = b))
      simp only [decide_eq_true_eq] at calcSum
      simp only [pairSum, pins_absent a b l hl, add_zero, pins, true_and, before, ne, if_false, if_true]
      have row : pins a b a = (fun y => if y = b then (1:ℤ) else 0) := by
        funext y
        simp [pins]
      rw [row]
      rw [calcSum, uf]
      rfl
    · have e : l.map (pins a b x) = l.map (fun _ => (0:ℤ)) :=
        List.map_congr_left (fun y _ => by simp [pins, hxa])
      simp only [pairSum,e,sumZeros,zero_add]
      by_cases hxb : x = b
      · subst x
        simp [pins_second_absent a b l hl,before]
      · have hb₀ : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        simpa [before,hxa,hxb] using ih nl hb₀
private theorem before_drop_prefix (a b : α) (p s : List α) (ha : a ∉ p) (hb : b ∉ p) :
    before a b (p ++ s) = before a b s := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [List.mem_cons, not_or] at ha hb
    simpa [before, Ne.symm ha.1, Ne.symm hb.1] using ih ha.2 hb.2

private theorem swap_charge (p s : List α) (a b x y : α) (ha : a ∉ p) (hb : b ∉ p) (ne : a ≠ b) :
    charge (p ++ b :: a :: s) x y + pins b a x y =
      charge (p ++ a :: b :: s) x y + pins a b x y := by
  by_cases hab : x = a ∧ y = b
  · obtain ⟨rfl,rfl⟩ := hab
    simp [charge, before_drop_prefix _ _ _ _ ha hb, before_drop_prefix _ _ _ _ hb ha,
      pins,before,ne,Ne.symm ne]
  by_cases hba : x = b ∧ y = a
  · obtain ⟨rfl,rfl⟩ := hba
    simp [charge, before_drop_prefix _ _ _ _ ha hb, before_drop_prefix _ _ _ _ hb ha,
      pins,before,ne,Ne.symm ne]
  have h1 := (before_swap_rise p s a b x y)
  have h2 := (before_swap_rise p s b a x y)
  have e : before y x (p ++ b :: a :: s) = before y x (p ++ a :: b :: s) := by
    cases e1 : before y x (p ++ b :: a :: s) <;>
      cases e2 : before y x (p ++ a :: b :: s) <;>
      simp_all
  simp [charge,pins,hab,hba,e]

/-- With distinct keys and equal memberships, an adjacent transposition
adds or removes exactly one inversion and changes the potential by two. -/
theorem adjacent_potential_exact (l p s : List α) (a b : α)
    (nl : l.Nodup) (nq : (p ++ a :: b :: s).Nodup) (ha : a ∈ l) (hb : b ∈ l) :
    let d := 2 * inversions l (p ++ b :: a :: s) - 2 * inversions l (p ++ a :: b :: s)
    d = 2 ∨ d = -2 := by
  have hn := List.nodup_append.mp nq
  have pna : a ∉ p := fun h => hn.2.2 h (by simp)
  have pnb : b ∉ p := fun h => hn.2.2 h (by simp)
  have ne : a ≠ b := fun he => (List.nodup_cons.mp hn.2.1).1 (by simp [he])
  have eq := congrArg (fun w => pairSum w l) (funext fun x => funext fun y => swap_charge p s a b x y pna pnb ne)
  dsimp only at eq
  rw [pairSum_add, pairSum_add, pins_before a b l ne nl hb, pins_before b a l (Ne.symm ne) nl ha] at eq
  have hb' := before_pair l ne (Or.inl ha)
  simp only [inversions]
  cases h : before b a l <;> simp [h] at hb' eq <;> simp [hb'] at eq <;> omega

end CLRS.Amortized.MoveToFront
