import DynamicProgramming.IntervalDP

namespace CLRS.DynamicProgramming.StringBreak

open IntervalDP

/-- p lists the left endpoint, the required cut points, and the final right
endpoint. Cutting any position in a span costs the number of characters in it. -/
def span (p : ℕ → ℕ) : Penalty := fun i _ w => p (i+w) - p i

def cuts (i : ℕ) : Plan → List ℕ
  | .leaf => []
  | .split k l r => (i+k) :: (cuts i l ++ cuts (i+k) r)

theorem required_partition (i k w : ℕ) (hk : 0 < k) (hw : k < w) :
    List.range' (i+1) (w-1) =
      List.range' (i+1) (k-1) ++ (i+k) :: List.range' (i+k+1) (w-k-1) := by
  have tail : List.range' (i+k) (w-k) =
      (i+k) :: List.range' (i+k+1) (w-k-1) := by
    conv_lhs => rw [show w-k = (w-k-1)+1 by omega]
    rfl
  rw [← tail, ← show i+1+(k-1) = i+k by omega, List.range'_append_1]
  congr 1
  omega

theorem cuts_perm (i w : ℕ) (q : Plan) (hq : Shape q w) :
    (cuts i q).Perm (List.range' (i+1) (w-1)) := by
  induction q generalizing i w with
  | leaf => simp [cuts, show w = 1 from hq]
  | split k l r il ir =>
    obtain ⟨hk, hw, hl, hr⟩ := hq
    rw [cuts, required_partition i k w hk hw]
    exact (List.Perm.cons _ ((il i k hl).append (ir (i+k) (w-k) hr))).trans List.perm_middle.symm

theorem cuts_between (i w : ℕ) (q : Plan) (hq : Shape q w) (j : ℕ)
    (hj : j ∈ cuts i q) : i < j ∧ j < i+w := by
  have hm := (cuts_perm i w q hq).mem_iff.mp hj
  rw [List.mem_range'_1] at hm
  omega

/-- Operational cut sequences split at their first cut. Each piece thereafter
sees exactly the subsequence of remaining cuts on its side. -/
inductive Execution (p : ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ → Prop where
  | leaf (i : ℕ) : Execution p i 1 [] 0
  | split {i k w : ℕ} {rest : List ℕ} {a b : ℕ} (hk : 0 < k) (hw : k < w)
      (fresh : (i+k) ∉ rest)
      (l : Execution p i k (rest.filter fun j => decide (j < i+k)) a)
      (r : Execution p (i+k) (w-k) (rest.filter fun j => decide (i+k < j)) b) :
      Execution p i w ((i+k) :: rest) (a+b+span p i k w)

theorem execute_plan (p : ℕ → ℕ) (q : Plan) (i w : ℕ) (h : Shape q w) :
    Execution p i w (cuts i q) (cost (span p) i w q) := by
  induction q generalizing i w with
  | leaf =>
    change w = 1 at h
    subst w
    exact .leaf i
  | split k l r il ir =>
    obtain ⟨hk,hw,hl,hr⟩ := h
    have low (j : ℕ) (hj : j ∈ cuts i l) := cuts_between i k l hl j hj
    have high (j : ℕ) (hj : j ∈ cuts (i+k) r) := cuts_between (i+k) (w-k) r hr j hj
    have f₁ : ((cuts i l ++ cuts (i+k) r).filter fun j => decide (j < i+k)) = cuts i l := by
      rw [List.filter_append,
        List.filter_eq_self.mpr (fun j hj => decide_eq_true (low j hj).2),
        List.filter_eq_nil_iff.mpr (fun j hj h => (not_lt_of_ge (high j hj).1.le) (of_decide_eq_true h))]
      simp
    have f₂ : ((cuts i l ++ cuts (i+k) r).filter fun j => decide (i+k < j)) = cuts (i+k) r := by
      rw [List.filter_append,
        List.filter_eq_nil_iff.mpr (fun j hj h => (not_lt_of_ge (low j hj).2.le) (of_decide_eq_true h)),
        List.filter_eq_self.mpr (fun j hj => decide_eq_true (high j hj).1)]
      rfl
    refine .split hk hw ?_ (f₁.symm ▸ il i k hl) (f₂.symm ▸ ir (i+k) (w-k) hr)
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact lt_irrefl _ (low _ hm).2
    · exact lt_irrefl _ (high _ hm).1

/-- Every permutation of the prescribed positions has a valid execution.
The filters preserve the order of the cuts made within each piece. -/
theorem execution_exists (p : ℕ → ℕ) (i w : ℕ) (xs : List ℕ)
    (hw : 0 < w) (h : xs.Perm (List.range' (i+1) (w-1))) :
    ∃ c, Execution p i w xs c := by
  induction w using Nat.strong_induction_on generalizing i xs with
  | h w ih =>
    cases xs with
    | nil =>
      have e := h.length_eq
      simp only [List.length_nil, List.length_range'] at e
      have hw' : w = 1 := by omega
      subst w
      exact ⟨0,.leaf i⟩
    | cons j rest =>
      have jm := h.mem_iff.mp (List.mem_cons_self (a := j) (l := rest))
      rw [List.mem_range'_1] at jm
      obtain ⟨k,hk,hkw,rfl⟩ : ∃ k : ℕ, 0 < k ∧ k < w ∧ j = i+k :=
        ⟨j-i,by omega,by omega,by omega⟩
      let L := List.range' (i+1) (k-1)
      let R := List.range' (i+k+1) (w-k-1)
      have permr : rest.Perm (L ++ R) :=
        List.Perm.cons_inv (h.trans ((required_partition i k w hk hkw) ▸ List.perm_middle))
      have fresh : (i+k) ∉ rest :=
        (List.nodup_cons.mp (h.nodup_iff.mpr (List.nodup_range'))).1
      have lm (x : ℕ) (hx : x ∈ L) : x < i+k := by
        have hx := List.mem_range'_1.mp hx
        omega
      have rm (x : ℕ) (hx : x ∈ R) : i+k < x := by
        have hx := List.mem_range'_1.mp hx
        omega
      have lp : (rest.filter fun j => decide (j < i+k)).Perm L := by
        have f := permr.filter (fun j => decide (j < i+k))
        rwa [List.filter_append,
          List.filter_eq_self.mpr (fun x hx => decide_eq_true (lm x hx)),
          List.filter_eq_nil_iff.mpr (fun x hx e => (not_lt_of_ge (rm x hx).le) (of_decide_eq_true e)),
          List.append_nil] at f
      have rp : (rest.filter fun j => decide (i+k < j)).Perm R := by
        have f := permr.filter (fun j => decide (i+k < j))
        rwa [List.filter_append,
          List.filter_eq_nil_iff.mpr (fun x hx e => (not_lt_of_ge (lm x hx).le) (of_decide_eq_true e)),
          List.filter_eq_self.mpr (fun x hx => decide_eq_true (rm x hx)),
          List.nil_append] at f
      obtain ⟨a,ha⟩ := ih k hkw i _ hk lp
      obtain ⟨b,hb⟩ := ih (w-k) (by omega) (i+k) _ (by omega) rp
      exact ⟨_, .split hk hkw fresh ha hb⟩

theorem execution_shape {p : ℕ → ℕ} {i w : ℕ} {xs : List ℕ} {v : ℕ}
    (h : Execution p i w xs v) : ∃ q, Shape q w ∧ cost (span p) i w q = v := by
  induction h with
  | leaf => exact ⟨.leaf,rfl,rfl⟩
  | split hk hw _ hl hr il ir =>
    obtain ⟨l, hl, el⟩ := il
    obtain ⟨r, hr, er⟩ := ir
    exact ⟨.split _ l r, ⟨hk,hw,hl,hr⟩, by simp only [cost,el,er]⟩

def solveBreak (p : ℕ → ℕ) (n : ℕ) : ℕ × List ℕ :=
  let c := solve false (span p) n
  (c.value, (cuts 0 c.plan).map p)

theorem solve_spec (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    (solveBreak p n).2.Perm ((List.range' 1 (n-1)).map p) ∧
    ∀ xs v, Execution p 0 n xs v → (solveBreak p n).1 ≤ v := by
  have hs := solve_optimal false (span p) n hn
  refine ⟨(cuts_perm 0 n _ hs.1).map p, ?_⟩
  intro xs v h
  obtain ⟨q,hq,e⟩ := execution_shape h
  exact e ▸ hs.2.2 q hq

theorem solve_attains (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    let c := solve false (span p) n
    Execution p 0 n (cuts 0 c.plan) (solveBreak p n).1 := by
  dsimp [solveBreak]
  have hs := solve_optimal false (span p) n hn
  exact hs.2.1.symm ▸ execute_plan p _ 0 n hs.1

def exercise := solveBreak (fun i => ([0,2,8,10,20] : List ℕ)[i]?.getD 0) 4

theorem exercise_answer : exercise = (38,[10,2,8]) := by decide

end CLRS.DynamicProgramming.StringBreak
