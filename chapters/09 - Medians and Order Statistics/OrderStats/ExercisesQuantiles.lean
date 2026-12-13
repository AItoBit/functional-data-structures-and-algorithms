import OrderStats.ExercisesCut
import Mathlib.Algebra.BigOperators.Intervals

/-! # Quantiles from balanced recursion on the requested group count

The group widths are fixed by the caller. At each step select the
rank at the boundary between the two middle groups and recurse only
within the resulting two sides. -/
namespace CLRS.OrderStats.Exercises
variable {α : Type*} [LinearOrder α]

def groups (sel : Selector α) (widths : List ℕ) (xs : List α) : List (List α) × ℕ :=
  if h : 1 < widths.length then
    let a := widths.take (widths.length/2)
    let b := widths.drop (widths.length/2)
    let q := a.sum
    if hq : 0 < q ∧ q ≤ xs.length then
      let c := sel.cut xs (q-1) (by omega)
      let l := groups sel a (c.low ++ [c.pivot])
      let r := groups sel b c.high
      (l.1 ++ r.1, l.2+r.2+xs.length)
    else ([],0)
  else if widths.isEmpty then ([],0) else ([xs],0)
termination_by widths.length
decreasing_by all_goals simp [List.length_take,List.length_drop]; omega

def separated (ys : List (List α)) :=
  ys.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x ≤ y)

private theorem positive_sum {ws : List ℕ} (h : ∀ a ∈ ws, 0 < a) (hn : 0 < ws.length) :
    0 < ws.sum := by
  cases ws with
  | nil => simp at hn
  | cons a ws =>
    have H := h a (by simp)
    simp only [List.sum_cons]; omega

theorem groups_spec (sel : Selector α) (widths : List ℕ) (xs : List α)
    (pos : ∀ a ∈ widths, 0 < a) (sz : widths.sum = xs.length) :
    let b := (groups sel widths xs).1
    b.flatten.Perm xs ∧ b.map List.length = widths ∧ separated b := by
  rw [groups]
  split
  · rename_i h
    let a := widths.take (widths.length/2)
    let b := widths.drop (widths.length/2)
    have ap : ∀ i ∈ a, 0 < i := fun i hi => pos i (List.mem_of_mem_take hi)
    have bp : ∀ i ∈ b, 0 < i := fun i hi => pos i (List.mem_of_mem_drop hi)
    have e : a ++ b = widths := List.take_append_drop _ _
    have s : a.sum + b.sum = xs.length := by rw [← List.sum_append,e,sz]
    have al : 0 < a.length := by simp [a,List.length_take]; omega
    let q := a.sum
    have H : 0 < q ∧ q ≤ xs.length := ⟨positive_sum ap al,by omega⟩
    rw [dif_pos H]
    let c := sel.cut xs (q-1) (by omega)
    have lenL : a.sum = (c.low++[c.pivot]).length := by
      have := c.lowLength
      simp only [List.length_append,List.length_singleton]
      omega
    have lenR : b.sum = c.high.length := by
      have := c.highLength
      omega
    obtain ⟨lp,ll,ls⟩ := groups_spec sel a (c.low++[c.pivot]) ap lenL
    obtain ⟨rp,rl,rs⟩ := groups_spec sel b c.high bp lenR
    change ((groups sel a (c.low++[c.pivot])).1 ++ (groups sel b c.high).1).flatten.Perm xs ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simp only [List.flatten_append]
      exact (lp.append rp).trans (by simpa [List.append_assoc] using c.perm)
    · rw [List.map_append,ll,rl,e]
    · apply List.pairwise_append.mpr
      refine ⟨ls,rs,?_⟩
      intro u hu v hv x hx y hy
      have xmem := lp.mem_iff.mp (List.mem_flatten.mpr ⟨u,hu,hx⟩)
      have ymem := rp.mem_iff.mp (List.mem_flatten.mpr ⟨v,hv,hy⟩)
      have B := c.highOrder y ymem
      rcases List.mem_append.mp xmem with X|X
      · exact (c.lowOrder x X).trans B
      · rw [List.mem_singleton.mp X]; exact B
  · rename_i h
    cases widths with
    | nil =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using sz.symm)
      subst xs
      simp [separated]
    | cons w ws =>
      have : ws = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      subst ws
      simp [separated]
      simpa using sz.symm
termination_by widths.length
decreasing_by all_goals simp [a,b,List.length_take,List.length_drop]; omega

theorem groups_work (sel : Selector α) (widths : List ℕ) (xs : List α) :
    (groups sel widths xs).2 ≤ xs.length * Nat.clog 2 widths.length := by
  rw [groups]
  split
  · rename_i h
    let a := widths.take (widths.length/2)
    let b := widths.drop (widths.length/2)
    let q := a.sum
    by_cases H : 0 < q ∧ q ≤ xs.length
    · rw [dif_pos H]
      let c := sel.cut xs (q-1) (by omega)
      have ll := groups_work sel a (c.low++[c.pivot])
      have uu := groups_work sel b c.high
      let d := Nat.clog 2 ((widths.length+1)/2)
      have e : Nat.clog 2 widths.length = d+1 := by
        rw [Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ widths.length)]
        rfl
      have hal : Nat.clog 2 a.length ≤ d := Nat.clog_mono_right _ (by simp [a,List.length_take]; omega)
      have hbl : Nat.clog 2 b.length ≤ d := Nat.clog_mono_right _ (by simp [b,List.length_drop]; omega)
      have l := ll.trans (Nat.mul_le_mul_left _ hal)
      have r := uu.trans (Nat.mul_le_mul_left _ hbl)
      change (groups sel a (c.low ++ [c.pivot])).2+(groups sel b c.high).2+xs.length ≤ _
      rw [e,Nat.mul_add,Nat.mul_one]
      have hsum : (c.low++[c.pivot]).length+c.high.length = xs.length := by
        simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using c.perm.length_eq
      have B := Nat.add_le_add_right (Nat.add_le_add l r) xs.length
      rwa [← Nat.add_mul,hsum] at B
    · rw [dif_neg H]; exact Nat.zero_le _
  · split <;> exact Nat.zero_le _
termination_by widths.length
decreasing_by all_goals simp [a,List.length_take,List.length_drop]; omega

/-- Widths differ by at most one. Earlier groups take the remainder. -/
def evenWidths (n k : ℕ) : List ℕ :=
  List.replicate (n%k) (n/k+1) ++ List.replicate (k-n%k) (n/k)

theorem evenWidths_spec {n k : ℕ} (hk : 0 < k) (hle : k ≤ n) :
    (evenWidths n k).length = k ∧ (evenWidths n k).sum = n ∧
      ∀ a ∈ evenWidths n k, 0 < a ∧ (a = n/k ∨ a = n/k+1) := by
  have E := Nat.mod_add_div n k
  have h := Nat.mod_lt n hk
  have z : 0 < n/k := Nat.div_pos hle hk
  unfold evenWidths
  refine ⟨by simp; omega,?_,?_⟩
  · rw [List.sum_append,List.sum_replicate,List.sum_replicate,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      Nat.mul_add,Nat.mul_one,add_assoc,Nat.sub_mul]
    have H := Nat.mul_le_mul_right (n/k) h.le
    omega
  · intro a ha
    rcases List.mem_append.mp ha with e|e
    · have h := List.eq_of_mem_replicate e
      exact ⟨by omega,Or.inr h⟩
    · have h := List.eq_of_mem_replicate e
      exact ⟨by omega,Or.inl h⟩


def quantiles (sel : Selector α) (xs : List α) (k : ℕ) : List α :=
  let gs := (groups sel (evenWidths xs.length k) xs).1
  (gs.take (k-1)).filterMap List.max?

theorem max_is_boundary {a : List α} {x : α} (e : a.max? = some x) :
    x ∈ a ∧ ∀ y ∈ a, y ≤ x := by
  letI : Std.Antisymm ((· : α) ≤ ·) := ⟨fun _ _ h g => le_antisymm h g⟩
  apply (List.max?_eq_some_iff (fun _ => le_rfl) _ (fun _ _ _ => max_le_iff)).mp e
  intro u v
  rcases le_total u v with h|h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_left h)

theorem boundaries_count (ys : List (List α)) (h : ∀ a ∈ ys, 0 < a.length) :
    (ys.filterMap List.max?).length = ys.length := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have H := h a (by simp)
    have E : a.max? ≠ none := by
      intro e
      have := List.max?_eq_none_iff.mp e
      simp_all
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp E
    rw [List.filterMap_cons,hx]
    simp [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem quantile_spec (sel : Selector α) (xs : List α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ xs.length) :
    let gs := (groups sel (evenWidths xs.length k) xs).1
    gs.length = k ∧ gs.flatten.Perm xs ∧ separated gs ∧
      (∀ a ∈ gs, a.length = xs.length/k ∨ a.length = xs.length/k+1) ∧
      (quantiles sel xs k).length = k-1 ∧
      (groups sel (evenWidths xs.length k) xs).2 + xs.length ≤
        xs.length*(Nat.clog 2 k+1) := by
  obtain ⟨e,sz,P⟩ := evenWidths_spec hk hle
  obtain ⟨p,L,S⟩ := groups_spec sel (evenWidths xs.length k) xs (fun a ha => (P a ha).1) sz
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  let gs := (groups sel (evenWidths xs.length k) xs).1
  have E := congrArg List.length L
  simp only [List.length_map,e] at E
  have mem (a : List α) (ha : a ∈ gs) : a.length ∈ evenWidths xs.length k := by
    rw [← L]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  refine ⟨E,p,S,fun a ha => (P _ (mem a ha)).2,?_,?_⟩
  · unfold quantiles
    rw [boundaries_count _ (fun a ha => (P _ (mem a (List.mem_of_mem_take ha))).1)]
    rw [List.length_take,E,min_eq_left (by omega)]
  · have H := groups_work sel (evenWidths xs.length k) xs
    rw [e] at H
    simpa [Nat.mul_add] using Nat.add_le_add_right H xs.length

end CLRS.OrderStats.Exercises
