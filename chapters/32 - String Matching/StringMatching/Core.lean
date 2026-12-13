import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.StringMatching

/-- Zero-based shift. The guard distinguishes the last empty match from
out-of-range shifts past the end of the text. -/
def MatchAt (p t : List α) (s : ℕ) : Prop :=
  s ≤ t.length ∧ (t.drop s).take p.length = p

theorem MatchAt.fits {p t : List α} {s : ℕ} (h : MatchAt p t s) :
    s+p.length ≤ t.length := by
  have e := congrArg List.length h.2
  simp only [List.length_take,List.length_drop] at e
  have b := h.1
  omega

theorem matchAt_empty (t : List α) (s : ℕ) : MatchAt ([] : List α) t s ↔ s ≤ t.length := by
  simp [MatchAt]

theorem matchAt_append_iff {p t : List α} {s : ℕ} :
    MatchAt p t s ↔ ∃ l r, l.length = s ∧ t = l++p++r := by
  constructor
  · intro h
    refine ⟨t.take s,(t.drop s).drop p.length,?_ ,?_⟩
    · simp [Nat.min_eq_left h.1]
    · rw [List.append_assoc]
      have e := List.take_append_drop p.length (t.drop s)
      rw [h.2] at e
      rw [e,List.take_append_drop]
  · rintro ⟨l,r,hl,rfl⟩
    subst s
    simp [MatchAt,List.drop_append,List.take_append]

/-- Short-circuit prefix testing, with a count of the actual symbol comparisons. -/
def prefixCheck [DecidableEq α] : List α → List α → Bool × ℕ
  | [], _ => (true,0)
  | _::_, [] => (false,0)
  | x::xs, y::ys =>
    if x=y then
      let q := prefixCheck xs ys
      (q.1,q.2+1)
    else (false,1)

theorem prefixCheck_spec [DecidableEq α] (p t : List α) :
    (prefixCheck p t).1 = true ↔ t.take p.length = p := by
  induction p generalizing t with
  | nil => simp [prefixCheck]
  | cons x xs ih =>
    cases t with
    | nil => simp [prefixCheck]
    | cons y ys =>
      by_cases h : x=y <;>
        simp [prefixCheck,h,ih,eq_comm (a:=y) (b:=x)]

theorem prefixCheck_cost [DecidableEq α] (p t : List α) :
    (prefixCheck p t).2 ≤ p.length := by
  induction p generalizing t with
  | nil => simp [prefixCheck]
  | cons x xs ih =>
    cases t with
    | nil => simp [prefixCheck]
    | cons y ys =>
      by_cases h : x=y
      · simpa [prefixCheck,h] using ih ys
      · simp [prefixCheck,h]

theorem prefixCheck_success_cost [DecidableEq α] {p t : List α}
    (h : (prefixCheck p t).1 = true) : (prefixCheck p t).2 = p.length := by
  induction p generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases t with
    | nil => simp [prefixCheck] at h
    | cons y ys =>
      by_cases e : x=y
      · simp only [prefixCheck,e,if_true] at h ⊢
        exact congrArg (·+1) (ih h)
      · simp [prefixCheck,e] at h

def alignments (p t : List α) : List ℕ :=
  List.range (t.length+1-p.length)

def naive [DecidableEq α] (p t : List α) : List ℕ :=
  (alignments p t).filter fun s => (prefixCheck p (t.drop s)).1

theorem naive_correct [DecidableEq α] (p t : List α) (s : ℕ) :
    s ∈ naive p t ↔ MatchAt p t s := by
  simp only [naive,alignments,List.mem_filter,List.mem_range,prefixCheck_spec]
  constructor
  · rintro ⟨b,e⟩
    exact ⟨by omega,e⟩
  · intro h
    exact ⟨by have := h.fits; omega,h.2⟩

def naiveComparisons [DecidableEq α] (p t : List α) : ℕ :=
  ((alignments p t).map fun s => (prefixCheck p (t.drop s)).2).sum

theorem naive_cost [DecidableEq α] (p t : List α) :
    naiveComparisons p t ≤ (t.length+1-p.length)*p.length := by
  have bound (ss : List ℕ) :
      (ss.map fun s => (prefixCheck p (t.drop s)).2).sum ≤ ss.length*p.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have q := prefixCheck_cost p (t.drop s)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  simpa [naiveComparisons,alignments] using bound (alignments p t)

theorem naive_cost_replicate [DecidableEq α] (a : α) (n m : ℕ) :
    naiveComparisons (List.replicate m a) (List.replicate n a) = (n+1-m)*m := by
  have h (s : ℕ) (hs : s ∈ alignments (List.replicate m a) (List.replicate n a)) :
      (prefixCheck (List.replicate m a) ((List.replicate n a).drop s)).2 = m := by
    have hs : s < n+1-m := by simpa [alignments] using hs
    apply (prefixCheck_success_cost ?_).trans (List.length_replicate)
    apply (prefixCheck_spec _ _).mpr
    simp [List.drop_replicate,List.take_replicate,Nat.min_eq_left (show m ≤ n-s by omega)]
  unfold naiveComparisons
  rw [List.map_congr_left h]
  simp [alignments,List.map_const,List.sum_replicate,Nat.mul_comm]

end CLRS.StringMatching
