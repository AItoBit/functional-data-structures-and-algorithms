import MaximumFlow.PushRun

namespace CLRS.MaximumFlow.Push

/-- A weighted excess potential for proving termination of integral pushes. -/
def weightedExcess (s : Vertices n) (x : State n) : ℤ :=
  ∑ a, (if a = s then 0 else (x.height a : ℤ)) * excess x.flow a

theorem weightedExcess_nonnegative {c : Matrix n} {s : Vertices n} {x : State n}
    (ok : preflow c x.flow s) : 0 ≤ weightedExcess s x := by
  apply Finset.sum_nonneg
  intro a _
  by_cases ha : a = s
  · simp [ha]
  · simp only [if_neg ha]
    exact mul_nonneg (Int.ofNat_nonneg _) (ok.2.2 a ha)

theorem weightedExcess_push_lt {c : Matrix n} {s t u v : Vertices n} {x : State n}
    (hu : active s t x u) (arc : admissible c x u v) :
    weightedExcess s (push c x u v) < weightedExcess s x := by
  let w (a : Vertices n) : ℤ := if a = s then 0 else x.height a
  let d := amount c x u v
  have pos : 0 < d := lt_min hu.2.2 arc.1
  have wh : w v < w u := by
    have hh := arc.2
    by_cases h : v = s
    · simp [w,h,hu.1]
      omega
    · simp [w,h,hu.1]
      omega
  change (∑ a, w a * excess (pushFlow x.flow u v d) a) < (∑ a, w a * excess x.flow a)
  have terms (a b : Vertices n) : w a * (if a = b then d else 0) =
      if a = b then w b * d else 0 := by
    by_cases h : a = b <;> simp [h]
  simp only [excess_push,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    terms,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have strict := mul_lt_mul_of_pos_right wh pos
  omega

/-- Height budget decreases on every relabel operation. -/
def heightBudget (x : State n) : ℕ := ∑ a, (2*n - x.height a)

theorem heightBudget_bound (x : State n) : heightBudget x ≤ 2*n*n := by
  calc
    heightBudget x ≤ ∑ _ : Vertices n, 2*n := by
      exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = 2*n*n := by simp [Nat.mul_comm, Nat.mul_left_comm]

theorem relabel_budget {c : Matrix n} {s t u : Vertices n} {x : State n}
    (ok : Valid c s t x) (hu : active s t x u)
    (blocked : ∀ v, 0 < residual c x.flow u v → x.height u ≤ x.height v) :
    heightBudget (relabel c x u) < heightBudget x := by
  obtain ⟨good,inc⟩ := relabel_valid ok hu blocked
  have ha : active s t (relabel c x u) u := hu
  have bound := active_height_bound good ha
  have mem : u ∈ (Finset.univ : Finset (Vertices n)) := Finset.mem_univ _
  have parity :
      (∑ a ∈ (Finset.univ : Finset (Vertices n)).erase u,
        (2*n - (relabel c x u).height a)) =
      (∑ a ∈ (Finset.univ : Finset (Vertices n)).erase u, (2*n - x.height a)) := by
    apply Finset.sum_congr rfl
    intro a h
    have ne := Finset.ne_of_mem_erase h
    simp [relabel,setHeight,ne]
  have e1 := Finset.sum_erase_add (f := fun a => 2*n - (relabel c x u).height a) _ mem
  have e2 := Finset.sum_erase_add (f := fun a => 2*n - x.height a) _ mem
  dsimp only at e1 e2
  unfold heightBudget
  rw [← e1, ← e2, parity]
  omega

/-- A trace counts only executed operations. Each event records whether it
strictly decreased the height budget. -/
inductive Trace (c : Matrix n) (s t : Vertices n) :
    State n → List Bool → State n → Prop where
  | nil (x) : Trace c s t x [] x
  | cons {x y z flags} (step_eq : step c s t x = some y)
      (rest : Trace c s t y flags z) :
      Trace c s t x (decide (heightBudget y < heightBudget x) :: flags) z

def rank (s : Vertices n) (x : State n) : ℕ × ℕ :=
  (heightBudget x, (weightedExcess s x).toNat)

theorem next_rank {c : Matrix n} {s t u : Vertices n} {x : State n}
    (ok : Valid c s t x) (hu : active s t x u) :
    Prod.Lex (· < ·) (· < ·) (rank s (next c x u)) (rank s x) := by
  unfold next
  split
  · rename_i e
    apply Prod.Lex.left
    refine relabel_budget ok hu ?_
    intro v r
    have no := List.find?_eq_none.mp e v (List.mem_finRange v)
    have h := ok.2.2.2 u v r
    by_contra! p
    have eq : x.height u = x.height v+1 := by omega
    exact no (decide_eq_true (show admissible c x u v from ⟨r,eq⟩))
  · rename_i v e
    have yes : decide (admissible c x u v) = true :=
      List.find?_some (p := fun w => decide (admissible c x u w)) e
    have arc := of_decide_eq_true yes
    have down := weightedExcess_push_lt hu arc
    have low := weightedExcess_nonnegative (push_valid ok hu arc).1
    change Prod.Lex (· < ·) (· < ·)
      (heightBudget x, (weightedExcess s (push c x u v)).toNat)
      (heightBudget x, (weightedExcess s x).toNat)
    apply Prod.Lex.right
    omega

theorem step_rank {c : Matrix n} {s t : Vertices n} {x y : State n}
    (ok : Valid c s t x) (h : step c s t x = some y) :
    Prod.Lex (· < ·) (· < ·) (rank s y) (rank s x) := by
  unfold step at h
  cases e : (List.finRange n).find? (fun u => decide (active s t x u)) with
  | none => simp [e] at h
  | some u =>
    simp [e] at h
    subst y
    have yes : decide (active s t x u) = true :=
      List.find?_some (p := fun w => decide (active s t x w)) e
    exact next_rank ok (of_decide_eq_true yes)

theorem step_budget_le {c : Matrix n} {s t : Vertices n} {x y : State n}
    (ok : Valid c s t x) (h : step c s t x = some y) :
    heightBudget y ≤ heightBudget x := by
  have lex := step_rank ok h
  change Prod.Lex (· < ·) (· < ·)
    (heightBudget y, (weightedExcess s y).toNat)
    (heightBudget x, (weightedExcess s x).toNat) at lex
  have mono {a b : ℕ × ℕ} (h : Prod.Lex (· < ·) (· < ·) a b) : a.1 ≤ b.1 := by
    cases h with
    | left _ _ h => exact h.le
    | right _ _ => exact Nat.le_refl _
  exact mono lex

/-- Each relabel strictly consumes the height budget. The bound applies to
every finite execution prefix. -/
theorem trace_budget {c : Matrix n} {s t : Vertices n} {x y : State n} {flags : List Bool}
    (tr : Trace c s t x flags y) (ok : Valid c s t x) :
    (flags.filter id).length + heightBudget y ≤ heightBudget x := by
  induction tr with
  | nil => simp
  | @cons x y z flags heq rest ih =>
    have prev := ih (step_valid ok heq)
    have le := step_budget_le ok heq
    by_cases h : heightBudget y < heightBudget x
    · simp [h]
      omega
    · simpa [h] using prev.trans le

theorem trace_relabels_bound {c : Matrix n} {s t : Vertices n} {x y : State n}
    {flags : List Bool} (tr : Trace c s t x flags y) (ok : Valid c s t x) :
    (flags.filter id).length ≤ 2*n*n := by
  have h := (trace_budget tr ok).trans (heightBudget_bound x)
  omega

/-- Integral generic push–relabel with a machine-checked termination measure. -/
def runTotal (c : Matrix n) (s t : Vertices n) (x : State n) (ok : Valid c s t x) :
    {y : State n // Maximum c y.flow s t} :=
  match h : step c s t x with
  | none => ⟨x, inactive_maximum ok (step_none h)⟩
  | some y => runTotal c s t y (step_valid ok h)
termination_by rank s x
decreasing_by exact step_rank ok h

def genericTotal (c : Matrix n) (s t : Vertices n) (ne : s ≠ t)
    (cap : ∀ u v, 0 ≤ c u v) : {y : State n // Maximum c y.flow s t} :=
  runTotal c s t (initial c s) (initial_valid c s t ne cap)

/-- Exhaust all excess at the given vertex without a step limit. -/
def dischargeTotal (c : Matrix n) (s t u : Vertices n) (x : State n)
    (ok : Valid c s t x) : {y : State n // Valid c s t y ∧ ¬ active s t y u} :=
  if hu : active s t x u then
    dischargeTotal c s t u (next c x u) (next_valid ok hu)
  else ⟨x,ok,hu⟩
termination_by rank s x
decreasing_by exact next_rank ok hu

end CLRS.MaximumFlow.Push
