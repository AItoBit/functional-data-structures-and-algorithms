import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CLRS.StringMatching.Repetition

variable {α : Type}

/-- Concatenate a word exactly r times. -/
def wordPower (u : List α) : ℕ → List α
  | 0 => []
  | r+1 => wordPower u r ++ u

@[simp] theorem length_wordPower (u : List α) (r : ℕ) :
    (wordPower u r).length = r * u.length := by
  induction r with
  | zero => simp [wordPower]
  | succ r ih => simp [wordPower, ih, Nat.succ_mul]

/-- Every length-d block wholly contained in a periodic prefix is its first block. -/
theorem equal_block (p : List α) (d q : ℕ)
    (periodic : ∀ i, i+d < q → p[i+d]? = p[i]?)
    (r : ℕ) (bound : (r+1)*d ≤ q) :
    (p.drop (r*d)).take d = p.take d := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop]
    induction r with
    | zero => simp
    | succ r ih =>
      have hr : (r+1)*d ≤ (r+1+1)*d := Nat.mul_le_mul_right d (by omega)
      have hd : r*d+i+d < q := by
        simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at bound
        omega
      rw [show (r+1)*d+i = r*d+i+d by rw [Nat.add_mul, Nat.one_mul]; omega,
        periodic _ hd]
      exact ih (hr.trans bound)
  · rw [List.getElem?_take_eq_none (Nat.le_of_not_gt hi), List.getElem?_take_eq_none (Nat.le_of_not_gt hi)]

theorem periodic_wordPower (p : List α) (d q : ℕ)
    (periodic : ∀ i, i+d < q → p[i+d]? = p[i]?)
    (r : ℕ) (bound : r*d ≤ q) :
    p.take (r*d) = wordPower (p.take d) r := by
  induction r with
  | zero => simp [wordPower]
  | succ r ih =>
    have hr : r*d ≤ (r+1)*d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.succ_mul, List.take_add, ih (hr.trans bound),
      equal_block p d q periodic r bound, wordPower]

/-- Identify a feasible repetition count by comparing complete copies of the first block. -/
def repeatsWith [DecidableEq α] (p : List α) (r : ℕ) : Bool :=
  decide (0 < r ∧ p = wordPower (p.take (p.length/r)) r)

/-- The empty word is assigned zero; problem 32-1 uses only nonempty prefixes. -/
def factor [DecidableEq α] (p : List α) : ℕ :=
  (List.range (p.length+1)).foldl (fun best r => if repeatsWith p r then max best r else best) 0

def factorPrefix [DecidableEq α] (p : List α) (i : ℕ) : ℕ := factor (p.take i)

def factors [DecidableEq α] (p : List α) : List ℕ :=
  (List.range p.length).map fun i => factorPrefix p (i+1)

def maximumFactor [DecidableEq α] (p : List α) : ℕ := p.length
  |> List.range |> List.foldl (fun best i => max best (factorPrefix p (i+1))) 0

private theorem fold_bound {β : Type} (score : β → ℕ) (l : List β) (acc : ℕ) (r : β)
    (hr : r ∈ l) : score r ≤ l.foldl (fun best i => max best (score i)) acc := by
  induction l generalizing acc with
  | nil => simp at hr
  | cons i l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · have stay : ∀ (rest : List β) (q : ℕ), q ≤ rest.foldl (fun best i => max best (score i)) q := by
        intro rest
        induction rest with
        | nil => intro q; exact le_rfl
        | cons j rest hj =>
          intro q
          exact (le_max_left _ _).trans (hj _)
      exact (le_max_right _ _).trans (stay _ _)
    · exact ih _ hr

private theorem fold_filter {β : Type} (score : β → ℕ) (test : β → Bool)
    (l : List β) (acc : ℕ) :
    l.foldl (fun best i => if test i then max best (score i) else best) acc =
      (l.filter test).foldl (fun best i => max best (score i)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons i l ih => cases h : test i <;> simp [h, ih]

theorem factor_lower [DecidableEq α] (p u : List α) (r : ℕ)
    (positive : 0 < r) (nonempty : u ≠ []) (eq : p = wordPower u r) :
    r ≤ factor p := by
  have up : 0 < u.length := List.length_pos_iff.mpr nonempty
  have rp : r ≤ p.length := by rw [eq, length_wordPower]; exact Nat.le_mul_of_pos_right _ up
  have recovers : p.take (p.length/r) = u := by
    have divEq : p.length/r = u.length := by
      rw [eq, length_wordPower, Nat.mul_comm, Nat.mul_div_cancel _ positive]
    rw [divEq,eq]
    have pref (r : ℕ) (hr : 0 < r) : u <+: wordPower u r := by
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simp [wordPower]
        | succ r => exact (ih (Nat.succ_pos _)).trans (List.prefix_append _ _)
    exact (List.prefix_iff_eq_take.mp (pref r positive)).symm
  unfold factor
  rw [show (List.range (p.length+1)).foldl (fun best r => if repeatsWith p r then max best r else best) 0 = _ from fold_filter (fun r : ℕ => r) (repeatsWith p) _ _]
  exact fold_bound id _ _ r (List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega), by simp only [repeatsWith, decide_eq_true_eq, recovers]; exact ⟨positive,eq⟩⟩)

private theorem fold_mem_or (l : List ℕ) (acc : ℕ) :
    l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rcases ih (max acc i) with e | h
    · by_cases order : acc ≤ i
      · right
        rw [e,max_eq_right order]
        exact List.mem_cons_self
      · exact Or.inl (e.trans (max_eq_left (le_of_not_ge order)))
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- `factor` computes the greatest number of copies of a nonempty block. -/
theorem factor_exact [DecidableEq α] (p : List α) (nonempty : p ≠ []) :
    (∃ u, u ≠ [] ∧ 0 < factor p ∧ p = wordPower u (factor p)) ∧
    ∀ u r, u ≠ [] → 0 < r → p = wordPower u r → r ≤ factor p := by
  constructor
  · have one : 1 ≤ factor p := factor_lower p p 1 (by decide) nonempty (by simp [wordPower])
    let valid := (List.range (p.length+1)).filter (repeatsWith p)
    have fold : factor p = valid.foldl max 0 := by
      unfold factor
      exact fold_filter (fun r : ℕ => r) (repeatsWith p) _ _
    have mem : factor p ∈ valid := by
      rcases fold_mem_or valid 0 with hz | hm
      · omega
      · exact fold.symm ▸ hm
    have result : repeatsWith p (factor p) = true := (List.mem_filter.mp mem).2
    have ⟨positive,eq⟩ := of_decide_eq_true result
    refine ⟨p.take (p.length/factor p),?_,positive,eq⟩
    intro z
    have vacuous (r : ℕ) : wordPower ([] : List α) r = [] := by
      induction r with
      | zero => rfl
      | succ r ih => simp [wordPower,ih]
    rw [z,vacuous] at eq
    exact nonempty eq
  · intro u r hu hr eq
    exact factor_lower p u r hr hu eq

theorem maximumFactor_lower [DecidableEq α] (p : List α) {j : ℕ}
    (jpos : 0 < j) (jbound : j ≤ p.length) :
    factorPrefix p j ≤ maximumFactor p := by
  have h := fold_bound (fun i => factorPrefix p (i+1)) (List.range p.length) 0 (j-1)
    (List.mem_range.mpr (by omega))
  simpa [maximumFactor, show j-1+1=j by omega] using h

theorem maximumFactor_attained [DecidableEq α] (p : List α) (h : 0 < maximumFactor p) :
    ∃ j, 0 < j ∧ j ≤ p.length ∧ maximumFactor p = factorPrefix p j := by
  let scores := (List.range p.length).map fun i => factorPrefix p (i+1)
  have f : maximumFactor p = scores.foldl max 0 := by
    simp [maximumFactor,scores,List.foldl_map]
  rcases fold_mem_or scores 0 with hz | hm
  · omega
  · rw [← f] at hm
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hm
    exact ⟨i+1,by omega, List.mem_range.mp hi,eq.symm⟩

/-- An alignment found inside a matched prefix forces that prefix to be periodic. -/
theorem overlap_period (p t : List α) {s q d : ℕ}
    (seen : (t.drop s).take q = p.take q)
    (later : (t.drop (s+d)).take p.length = p)
    (hq : q ≤ p.length) :
    ∀ i, i+d < q → p[i+d]? = p[i]? := by
  intro i hi
  have left := congrArg (fun z : List α => z[i+d]?) seen
  have right := congrArg (fun z : List α => z[i]?) later
  simp only [List.getElem?_take_of_lt hi, List.getElem?_drop] at left
  dsimp only at right
  rw [List.getElem?_take_of_lt (by omega : i < p.length),List.getElem?_drop] at right
  have mid : s+(i+d) = (s+d)+i := by omega
  rw [mid] at left
  exact left.symm.trans right

/-- The gap of every later occurrence is at least the repetition matcher jump.
Equivalently, if d*k ≤ q, a shifted occurrence would force a prefix with k copies. -/
theorem skip_sound [DecidableEq α] (p t : List α) {s q d : ℕ}
    (seen : (t.drop s).take q = p.take q)
    (hq : q ≤ p.length) (hd : 0 < d) (skip : (maximumFactor p + 1)*d ≤ q) :
    (t.drop (s+d)).take p.length ≠ p := by
  intro later
  let k := maximumFactor p+1
  have kd : 0 < k*d := Nat.mul_pos (by dsimp [k]; omega) hd
  have bound : k*d ≤ p.length := skip.trans hq
  have dlen : d ≤ p.length := by
    have z : d ≤ k*d := Nat.le_mul_of_pos_left _ (by dsimp [k]; omega)
    exact z.trans bound
  have nonempty : p.take d ≠ [] := by
    intro he
    have sz := congrArg List.length he
    simp [List.length_take, Nat.min_eq_left dlen] at sz
    omega
  have copies := periodic_wordPower p d q (overlap_period p t seen later hq) k skip
  have r := factor_lower (p.take (k*d)) (p.take d) k (by dsimp [k]; omega) nonempty copies
  have upper := maximumFactor_lower p kd bound
  exact (Nat.not_succ_le_self (maximumFactor p)) (r.trans upper)

end CLRS.StringMatching.Repetition
