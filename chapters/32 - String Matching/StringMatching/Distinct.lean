import StringMatching.Core
import Mathlib.Data.List.Nodup

namespace CLRS.StringMatching

variable {α : Type} [DecidableEq α]

def matched : List α → List α → ℕ
  | x::xs,y::ys => if x=y then 1+matched xs ys else 0
  | _,_ => 0

theorem matched_bounds (p t : List α) :
    matched p t ≤ p.length ∧ matched p t ≤ t.length ∧
    t.take (matched p t) = p.take (matched p t) := by
  induction p generalizing t with
  | nil => simp [matched]
  | cons x xs ih =>
    cases t with
    | nil => simp [matched]
    | cons y ys =>
      by_cases eq : x=y
      · subst y
        obtain ⟨a,b,c⟩ := ih ys
        have h : 1+matched xs ys = matched xs ys+1 := Nat.add_comm _ _
        simp [matched,h,a,b,c]
      · simp [matched,eq]

theorem prefix_cost_matched (p t : List α) :
    (prefixCheck p t).2 ≤ matched p t+1 := by
  induction p generalizing t with
  | nil => simp [prefixCheck,matched]
  | cons x xs ih =>
    cases t with
    | nil => simp [prefixCheck,matched]
    | cons y ys =>
      by_cases h : x=y
      · have tail := ih ys
        simp only [prefixCheck,matched,h,if_true]
        omega
      · simp [prefixCheck,matched,h]

theorem matched_full (p t : List α) :
    matched p t = p.length ↔ MatchAt p t 0 := by
  simp only [MatchAt, Nat.zero_le, List.drop_zero,true_and]
  constructor
  · intro eq
    simpa [eq] using (matched_bounds p t).2.2
  · intro eq
    induction p generalizing t with
    | nil => rfl
    | cons x xs ih =>
      cases t with
      | nil => simp at eq
      | cons y ys =>
        simp only [List.length_cons,List.take_succ_cons,List.cons.injEq] at eq
        obtain ⟨rfl,e⟩ := eq
        simp [matched,ih _ e,Nat.add_comm]

/-- Every strictly internal matched position already holds a different first symbol. -/
theorem distinct_skip {p t : List α} (nd : p.Nodup) {s : ℕ}
    (hs : 0 < s) (h : s < matched p t) : ¬ MatchAt p t s := by
  intro hit
  have pm := (matched_bounds p t).1
  have small : s < p.length := h.trans_le pm
  have first : 0 < p.length := hs.trans small
  have mid := congrArg (fun l : List α => l[s]?) (matched_bounds p t).2.2
  dsimp only at mid
  rw [List.getElem?_take_of_lt h,List.getElem?_take_of_lt h] at mid
  have hd := congrArg (fun l : List α => l[0]?) hit.2
  dsimp only at hd
  rw [List.getElem?_take_of_lt first,List.getElem?_drop,Nat.add_zero] at hd
  exact List.nodup_iff_getElem?_ne_getElem?.mp nd 0 s hs small (hd.symm.trans mid)

def jump (p t : List α) : ℕ := max 1 (matched p t)

theorem jump_positive (p t : List α) : 0 < jump p t := by
  unfold jump
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)

/-- Return matches relative to the remaining text and a comparison budget. -/
def distinctScan (p : List α) (t : List α) : List ℕ × ℕ :=
  match t with
  | [] => (if p.isEmpty then [0] else [],0)
  | y::ys =>
    let k := jump p (y::ys)
    let rest := distinctScan p ((y::ys).drop k)
    let first := if matched p (y::ys) = p.length then [0] else []
    (first ++ rest.1.map (k+·), rest.2 + matched p (y::ys) + 1)
termination_by t.length
decreasing_by
  have h := jump_positive p (y::ys)
  rw [List.length_drop]
  simp only [List.length_cons]
  omega

theorem distinctScan_spec (p : List α) (nd : p.Nodup) (t : List α) (s : ℕ) :
    s ∈ (distinctScan p t).1 ↔ MatchAt p t s := by
  cases t with
  | nil =>
    cases p <;> simp [distinctScan,MatchAt,eq_comm]
  | cons y ys =>
    rw [distinctScan]
    let t := y::ys
    let j := jump p t
    have pos := jump_positive p t
    have bound : j ≤ t.length := by
      exact Nat.max_le.mpr ⟨by simp [t],(matched_bounds p t).2.1⟩
    change s ∈ (if matched p t = p.length then [0] else []) ++
      (distinctScan p (t.drop j)).1.map (j+·) ↔ _
    have shorter : (t.drop j).length < t.length := by
      rw [List.length_drop]
      omega
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · by_cases eq : matched p t = p.length
        · have e : s=0 := by simpa [eq] using h
          subst s
          exact (matched_full p t).mp eq
        · simp [eq] at h
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        have hit := (distinctScan_spec p nd (t.drop j) r).mp hr
        exact ⟨by change j+r ≤ t.length; have b := hit.1; simp only [List.length_drop] at b; omega,
          by simpa [MatchAt,List.drop_drop] using hit.2⟩
    · intro h
      by_cases eq : s=0
      · subst s
        apply List.mem_append_left
        simp [(matched_full p t).mpr h]
      · have ge : j ≤ s := by
          apply Nat.le_of_not_gt
          intro lt
          have lm : s < matched p t := by
            have hh : j = max 1 (matched p t) := rfl
            omega
          exact distinct_skip nd (Nat.pos_of_ne_zero eq) lm h
        let r := s-j
        have e : j+r=s := by dsimp [r]; omega
        have hit : MatchAt p (t.drop j) r := by
          refine ⟨?_,?_⟩
          · have b := h.1
            change s ≤ t.length at b
            simp only [List.length_drop]
            omega
          · rw [List.drop_drop,e]
            exact h.2
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨r,(distinctScan_spec p nd (t.drop j) r).mpr hit,e⟩
termination_by t.length
decreasing_by all_goals exact shorter

theorem distinctScan_cost (p t : List α) : (distinctScan p t).2 ≤ 2*t.length := by
  cases t with
  | nil => simp [distinctScan]
  | cons y ys =>
    let t := y::ys
    let j := jump p t
    have pos := jump_positive p t
    have bd : j ≤ t.length := Nat.max_le.mpr ⟨by simp [t],(matched_bounds p t).2.1⟩
    have shorter : (t.drop j).length < t.length := by rw [List.length_drop]; omega
    rw [distinctScan]
    change (distinctScan p (t.drop j)).2+matched p t+1 ≤ 2*t.length
    have h := distinctScan_cost p (t.drop j)
    rw [List.length_drop] at h
    have mh : matched p t ≤ j := Nat.le_max_right _ _
    omega
termination_by t.length
decreasing_by exact shorter

/-- Report absolute shifts as they are found. Sharing the prefix length
avoids a second comparison pass, and storing absolute shifts avoids repeated
traversals of the output list. -/
def distinctFrom (p : List α) (t : List α) (base : ℕ) : List ℕ × ℕ :=
  match t with
  | [] => (if p.isEmpty then [base] else [],0)
  | y::ys =>
    let m := matched p (y::ys)
    let k := max 1 m
    let rest := distinctFrom p ((y::ys).drop k) (base+k)
    (if m=p.length then base::rest.1 else rest.1, rest.2+m+1)
termination_by t.length
decreasing_by
  have h := jump_positive p (y::ys)
  rw [List.length_drop]
  simp only [List.length_cons]
  change 0 < max 1 (matched p (y::ys)) at h
  omega

theorem distinctFrom_refines (p t : List α) (base : ℕ) :
    distinctFrom p t base =
      ((distinctScan p t).1.map (base+·),(distinctScan p t).2) := by
  cases t with
  | nil => by_cases b : p.isEmpty <;> simp [distinctFrom,distinctScan,b]
  | cons y ys =>
    let t := y::ys
    let j := jump p t
    have pos := jump_positive p t
    have shorter : (t.drop j).length < t.length := by
      rw [List.length_drop]
      simp only [t,List.length_cons]
      omega
    rw [distinctFrom,distinctScan]
    change (ite (matched p t = p.length) (base :: (distinctFrom p (t.drop j) (base+j)).1)
      (distinctFrom p (t.drop j) (base+j)).1, (distinctFrom p (t.drop j) (base+j)).2 + matched p t+1) =
      (((if matched p t = p.length then [0] else []) ++
        (distinctScan p (t.drop j)).1.map (j+·)).map (base+·),
          (distinctScan p (t.drop j)).2+matched p t+1)
    rw [distinctFrom_refines p (t.drop j) (base+j)]
    by_cases b : matched p t = p.length <;>
      simp [b,List.map_map,Function.comp_def,Nat.add_assoc]
termination_by t.length
decreasing_by exact shorter

def distinctMatch (p t : List α) : List ℕ × ℕ := distinctFrom p t 0

theorem distinctMatch_correct (p t : List α) (nd : p.Nodup) (s : ℕ) :
    s ∈ (distinctMatch p t).1 ↔ MatchAt p t s := by
  simpa [distinctMatch,distinctFrom_refines] using distinctScan_spec p nd t s

theorem distinctMatch_cost (p t : List α) : (distinctMatch p t).2 ≤ 2*t.length := by
  simpa [distinctMatch,distinctFrom_refines] using distinctScan_cost p t

end CLRS.StringMatching
