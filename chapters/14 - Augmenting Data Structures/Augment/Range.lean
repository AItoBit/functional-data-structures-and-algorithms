import RedBlack.ExamplesProperties

namespace CLRS.Augment.Range
open CLRS.RedBlack

variable {α : Type*} [LinearOrder α]

/-- A missing bound means that the entire subtree satisfies that bound. -/
def lower (lo : Option α) (x : α) : Bool :=
  match lo with | none => true | some a => decide (a ≤ x)

def upper (hi : Option α) (x : α) : Bool :=
  match hi with | none => true | some b => decide (x ≤ b)

def keep (lo hi : Option α) (x : α) : Bool := lower lo x && upper hi x

theorem lower_mono (lo : Option α) {x y : α} (h : x ≤ y) :
    lower lo x = true → lower lo y = true := by
  cases lo with
  | none => simp [lower]
  | some a => simpa [lower] using (fun (k : a ≤ x) => k.trans h)

theorem upper_anti (hi : Option α) {x y : α} (h : x ≤ y) :
    upper hi y = true → upper hi x = true := by
  cases hi with
  | none => simp [upper]
  | some b => simpa [upper] using (fun (k : y ≤ b) => h.trans k)

/-- Prepend the selected inorder keys to an output buffer. Each live node visit
costs one unit. No temporary output lists are concatenated during recursion. -/
def run : Tree α → Option α → Option α → List α → List α × ℕ
  | .empty, _, _, out => (out, 0)
  | .node _ l x r, lo, hi, out =>
    if lower lo x then
      if upper hi x then
        let qr := run r none hi out
        let ql := run l lo none (x :: qr.1)
        (ql.1, ql.2 + qr.2 + 1)
      else
        let q := run l lo hi out
        (q.1, q.2 + 1)
    else
      let q := run r lo hi out
      (q.1, q.2 + 1)

def allowance (lo hi : Option α) (t : Tree α) :=
  (if lo.isSome then height t else 0) + (if hi.isSome then height t else 0)

omit [LinearOrder α] in
private theorem filter_false {xs : List α} {f : α → Bool}
    (h : ∀ x ∈ xs, f x = false) : xs.filter f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem run_spec (t : Tree α) (ord : (inorder t).Pairwise (· < ·))
    (lo hi : Option α) (out : List α) :
    (run t lo hi out).1 = (inorder t).filter (keep lo hi) ++ out ∧
    ((inorder t).filter (keep lo hi)).length ≤ (run t lo hi out).2 ∧
    (run t lo hi out).2 ≤ ((inorder t).filter (keep lo hi)).length + allowance lo hi t := by
  induction t generalizing lo hi out with
  | empty => simp [run, inorder, allowance, height]
  | node c l x r hl hr =>
    have sp := List.pairwise_append.mp ord
    have right := List.pairwise_cons.mp sp.2.1
    have lx : ∀ a ∈ inorder l, a < x := fun a ha => sp.2.2 a ha x (by simp)
    have xr := right.1
    simp only [run, inorder, List.filter_append]
    by_cases hLo : lower lo x = true
    · rw [if_pos hLo]
      by_cases hHi : upper hi x = true
      · rw [if_pos hHi]
        have Leq : (inorder l).filter (keep lo none) = (inorder l).filter (keep lo hi) := by
          apply List.filter_congr
          intro y hy
          simp only [keep, upper_anti hi (lx y hy).le hHi]; rfl
        have Req : (inorder r).filter (keep none hi) = (inorder r).filter (keep lo hi) := by
          apply List.filter_congr
          intro y hy
          simp [keep, lower_mono lo (xr y hy).le hLo, show lower none y = true from rfl]
        obtain ⟨ER, LR, UR⟩ := hr right.2 none hi out
        obtain ⟨EL, LL, UL⟩ := hl sp.1 lo none (x :: (run r none hi out).1)
        rw [Leq] at EL LL UL
        rw [Req] at ER LR UR
        have hx : keep lo hi x = true := by simp [keep, hLo, hHi]
        simp only [List.filter_cons, hx, if_true, List.length_append,
          List.length_cons]
        refine ⟨by rw [EL, ER]; simp [List.append_assoc], by omega, ?_⟩
        cases lo <;> cases hi <;> simp [allowance, height] at UL UR ⊢ <;> omega
      · rw [if_neg hHi]
        have Rnil : (inorder r).filter (keep lo hi) = [] := by
          apply filter_false
          intro y hy
          have bad : upper hi y = false := Bool.eq_false_iff.mpr (fun ey => hHi (upper_anti hi (xr y hy).le ey))
          simp [keep, bad]
        have bad : keep lo hi x = false := by simp [keep, Bool.eq_false_iff.mpr hHi]
        obtain ⟨E, L, U⟩ := hl sp.1 lo hi out
        simp only [List.filter_cons, bad, Bool.false_eq_true, if_false, Rnil, List.append_nil]
        refine ⟨E, by omega, ?_⟩
        cases hi with
        | none => simp [upper] at hHi
        | some b => cases lo <;> simp [allowance, height] at U ⊢ <;> omega
    · rw [if_neg hLo]
      have Lnil : (inorder l).filter (keep lo hi) = [] := by
        apply filter_false
        intro y hy
        have bad : lower lo y = false := Bool.eq_false_iff.mpr (fun ey => hLo (lower_mono lo (lx y hy).le ey))
        simp [keep, bad]
      have bad : keep lo hi x = false := by simp [keep, Bool.eq_false_iff.mpr hLo]
      obtain ⟨E, L, U⟩ := hr right.2 lo hi out
      simp only [List.filter_cons, bad, Bool.false_eq_true, if_false, Lnil, List.nil_append]
      refine ⟨E, by omega, ?_⟩
      cases lo with
      | none => simp [lower] at hLo
      | some a => cases hi <;> simp [allowance, height] at U ⊢ <;> omega

def enumerate (t : Tree α) (a b : α) := run t (some a) (some b) []

theorem enumerate_spec {t : Tree α} (v : Valid t) (a b : α) :
    (enumerate t a b).1 = (inorder t).filter (fun x => decide (a ≤ x) && decide (x ≤ b)) ∧
    (enumerate t a b).1.length ≤ (enumerate t a b).2 ∧
    (enumerate t a b).2 ≤ (enumerate t a b).1.length + 4 * Nat.log 2 (size t + 1) := by
  obtain ⟨E, L, U⟩ := run_spec t v.1 (some a) (some b) []
  have h := height_bound v
  have E' : (enumerate t a b).1 = ((inorder t).filter (keep (some a) (some b))) := by simpa [enumerate] using E
  refine ⟨E', ?_, ?_⟩
  · rw [E']; exact L
  · rw [E']
    simp [allowance] at U
    exact U.trans (by omega)

/-- Visiting the range without either bound visits every live node exactly once. -/
theorem full_range_work (t : Tree α) (ord : (inorder t).Pairwise (· < ·)) :
    (run t none none []).2 = size t := by
  obtain ⟨_, L, U⟩ := run_spec t ord none none []
  have E : (inorder t).filter (keep none none) = inorder t := by
    apply List.filter_eq_self.mpr
    intro x h
    rfl
  rw [E, size_inorder] at L U
  simp [allowance] at U
  omega

def rightHeight : CLRS.RedBlack.Tree α → ℕ
  | .empty => 0
  | .node _ _ _ r => rightHeight r + 1

/-- A range to the right of all keys traces exactly one boundary spine. -/
theorem empty_right_work (t : Tree α) (a b : α)
    (all : ∀ x ∈ inorder t, x < a) : (enumerate t a b).2 = rightHeight t := by
  unfold enumerate
  induction t with
  | empty => rfl
  | node c l x r il ir =>
    have h : x < a := all x (List.mem_append_right _ (List.mem_cons_self ..))
    have hr : ∀ z ∈ inorder r, z < a := fun z hz =>
      all z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    simp [run, lower, not_le.mpr h, ir hr, rightHeight]

omit [LinearOrder α] in
@[simp] theorem rightHeight_label (s : ℕ) (t : CLRS.RedBlack.Tree α) :
    rightHeight (label s t) = rightHeight t := by
  induction t generalizing s with
  | empty => rfl
  | node c l x r il ir => simp [label,rightHeight,ir]

omit [LinearOrder α] in
@[simp] theorem rightHeight_allBlack (x : α) (k : ℕ) : rightHeight (allBlack x k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [allBlack,rightHeight,ih]

/-- At sizes 2^k-1, the empty-result boundary query can require exactly k visits. -/
theorem empty_result_lower (k : ℕ) :
    ∃ t : CLRS.RedBlack.Tree ℕ, Valid t ∧ size t + 1 = 2^k ∧
      (enumerate t (2^k) (2^k)).1 = [] ∧ (enumerate t (2^k) (2^k)).2 = k := by
  let t := label 0 (allBlack () k)
  have v : Valid t := label_valid (allBlack_balanced () k) (allBlack_color () k) 0
  have all : ∀ x ∈ inorder t, x < 2^k := by
    intro x hx
    rw [show t = label 0 (allBlack () k) from rfl, label_inorder, List.mem_range'] at hx
    have H := allBlack_size () k
    simp at hx
    omega
  refine ⟨t,v,by simp [t,allBlack_size],?_,?_⟩
  · rw [(enumerate_spec v _ _).1]
    exact filter_false (fun x hx => by simp [not_le.mpr (all x hx)])
  · rw [empty_right_work t _ _ all]
    simp [t]

end CLRS.Augment.Range
