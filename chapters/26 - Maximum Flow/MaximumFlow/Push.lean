import MaximumFlow.Network
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.Ring.Int

namespace CLRS.MaximumFlow.Push

abbrev Vertices (n : ℕ) := Fin n
abbrev Matrix (n : ℕ) := Vertices n → Vertices n → ℤ

structure State (n : ℕ) where
  flow : Matrix n
  height : Vertices n → ℕ

def preflow (c f : Matrix n) (s : Vertices n) : Prop :=
  (∀ u v, 0 ≤ f u v) ∧ (∀ u v, f u v ≤ c u v) ∧
  ∀ u, u ≠ s → 0 ≤ ∑ v, (f v u - f u v)

def excess (f : Matrix n) (u : Vertices n) : ℤ := ∑ v, (f v u - f u v)
def residual (c f : Matrix n) (u v : Vertices n) : ℤ := c u v - f u v + f v u

def heights (c : Matrix n) (s t : Vertices n) (x : State n) : Prop :=
  x.height s = n ∧ x.height t = 0 ∧
  ∀ u v, 0 < residual c x.flow u v → x.height u ≤ x.height v + 1

def Valid (c : Matrix n) (s t : Vertices n) (x : State n) : Prop :=
  preflow c x.flow s ∧ heights c s t x

def active (s t : Vertices n) (x : State n) (u : Vertices n) : Prop :=
  u ≠ s ∧ u ≠ t ∧ 0 < excess x.flow u

instance : Decidable (active s t x u) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def admissible (c : Matrix n) (x : State n) (u v : Vertices n) : Prop :=
  0 < residual c x.flow u v ∧ x.height u = x.height v + 1

instance : Decidable (admissible c x u v) := inferInstanceAs (Decidable (_ ∧ _))

def amount (c : Matrix n) (x : State n) (u v : Vertices n) : ℤ :=
  min (excess x.flow u) (residual c x.flow u v)

/-- Cancel existing counterflow first, then advance the remainder. For the
chapter's antiparallel-free input this reduces to its two textbook cases. -/
def pushFlow (f : Matrix n) (u v : Vertices n) (d : ℤ) : Matrix n :=
  let cancel := min d (f v u)
  fun a b => f a b + (if a = u ∧ b = v then d - cancel else 0) -
    (if a = v ∧ b = u then cancel else 0)

def push (c : Matrix n) (x : State n) (u v : Vertices n) : State n :=
  ⟨pushFlow x.flow u v (amount c x u v), x.height⟩

theorem admissible_ne {c : Matrix n} {x : State n} {u v : Vertices n}
    (h : admissible c x u v) : u ≠ v := by
  intro eq
  subst v
  have := h.2
  omega

theorem residual_push (c f : Matrix n) (u v a b : Vertices n) (d : ℤ) :
    residual c (pushFlow f u v d) a b =
      residual c f a b - (if a = u ∧ b = v then d else 0) +
        (if a = v ∧ b = u then d else 0) := by
  unfold residual pushFlow
  have q (z : ℤ) : (if b = u ∧ a = v then z else 0) = if a = v ∧ b = u then z else 0 := by
    by_cases h : a = v ∧ b = u
    · simp [h,h.1,h.2]
    · have h' : ¬ (b = u ∧ a = v) := fun h'' => h h''.symm
      simp [h,h']
  have r (z : ℤ) : (if b = v ∧ a = u then z else 0) = if a = u ∧ b = v then z else 0 := by
    by_cases h : a = u ∧ b = v
    · simp [h,h.1,h.2]
    · have h' : ¬ (b = v ∧ a = u) := fun h'' => h h''.symm
      simp [h,h']
  rw [q,r]
  have join (P : Prop) [Decidable P] (k : ℤ) :
      (if P then d - k else 0) + (if P then k else 0) = (if P then d else 0) := by
    split <;> simp_all
  have ha := join (a = u ∧ b = v) (min d (f v u))
  have hb := join (a = v ∧ b = u) (min d (f v u))
  omega

theorem excess_push (f : Matrix n) (u v a : Vertices n) (d : ℤ) :
    excess (pushFlow f u v d) a = excess f a -
      (if a = u then d else 0) + (if a = v then d else 0) := by
  unfold excess
  have eq (b : Vertices n) :
      pushFlow f u v d b a - pushFlow f u v d a b =
        (f b a - f a b) - (if a = u ∧ b = v then d else 0) +
          (if a = v ∧ b = u then d else 0) := by
    have e := residual_push (fun _ _ => 0) f u v a b d
    unfold residual at e
    omega
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have total (b c : Vertices n) : (∑ z : Vertices n, if a = b ∧ z = c then d else 0) =
      (if a = b then d else 0) := by
    by_cases h : a = b <;> simp [h, Finset.sum_ite_eq']
  rw [total u v, total v u]

theorem pushFlow_bounds {c f : Matrix n} {u v : Vertices n} {d : ℤ}
    (ne : u ≠ v) (lo : ∀ a b, 0 ≤ f a b) (hi : ∀ a b, f a b ≤ c a b)
    (hd : 0 ≤ d) (cap : d ≤ residual c f u v) :
    (∀ a b, 0 ≤ pushFlow f u v d a b) ∧ (∀ a b, pushFlow f u v d a b ≤ c a b) := by
  have nonnegCancel : 0 ≤ min d (f v u) := le_min hd (lo v u)
  have fwd : f u v + d - min d (f v u) ≤ c u v := by
    unfold residual at cap
    by_cases h : d ≤ f v u
    · simp [min_eq_left h]
      exact hi u v
    · rw [min_eq_right (by omega)]
      omega
  have ne' : v ≠ u := Ne.symm ne
  have bound (a b : Vertices n) :
      0 ≤ pushFlow f u v d a b ∧ pushFlow f u v d a b ≤ c a b := by
    by_cases ha : a = u ∧ b = v
    · obtain ⟨ha,hb⟩ := ha
      subst a
      subst b
      simp only [pushFlow, true_and, if_pos rfl, ne, ne', false_and, if_false, sub_zero]
      have h := min_le_left d (f v u)
      exact ⟨by have := lo u v; omega,by omega⟩
    · by_cases hb : a = v ∧ b = u
      · obtain ⟨ha,hb⟩ := hb
        subst a
        subst b
        simp only [pushFlow, true_and, if_pos rfl, ne, ne', false_and, if_false, add_zero]
        exact ⟨sub_nonneg.mpr (min_le_right _ _), by have := hi v u; omega⟩
      · simpa [pushFlow,ha,hb] using And.intro (lo a b) (hi a b)
  exact ⟨fun a b => (bound a b).1,fun a b => (bound a b).2⟩

theorem push_valid {c : Matrix n} {s t u v : Vertices n} {x : State n}
    (ok : Valid c s t x) (hu : active s t x u) (arc : admissible c x u v) :
    Valid c s t (push c x u v) := by
  rcases ok with ⟨⟨fl,fc,fe⟩,hs,ht,hr⟩
  let d := amount c x u v
  have d0 : 0 < d := lt_min hu.2.2 arc.1
  have dr : d ≤ residual c x.flow u v := min_le_right _ _
  have dx : d ≤ excess x.flow u := min_le_left _ _
  have ne := admissible_ne arc
  have ⟨low,high⟩ := pushFlow_bounds ne fl fc d0.le dr
  refine ⟨⟨low,high,?_⟩, hs,ht,?_⟩
  · intro a ha
    change 0 ≤ excess (pushFlow x.flow u v d) a
    rw [excess_push]
    by_cases eu : a = u
    · subst a
      simpa only [if_pos rfl,if_neg ne,add_zero] using sub_nonneg.mpr dx
    · by_cases ev : a = v
      · subst a
        simp only [if_neg eu,if_pos rfl,sub_zero]
        exact add_nonneg (fe v ha) d0.le
      · simpa only [if_neg eu,if_neg ev,sub_zero,add_zero] using fe a ha
  · intro a b edge
    change 0 < residual c (pushFlow x.flow u v d) a b at edge
    rw [residual_push] at edge
    change x.height a ≤ x.height b + 1
    by_cases fwd : a = u ∧ b = v
    · rcases fwd with ⟨rfl,rfl⟩
      exact arc.2.le
    · by_cases back : a = v ∧ b = u
      · rcases back with ⟨rfl,rfl⟩
        have h := arc.2
        omega
      · exact hr a b (by simpa [fwd,back] using edge)

theorem push_saturates_or_discharges {c : Matrix n} {s t u v : Vertices n} {x : State n}
    (_hu : active s t x u) (arc : admissible c x u v) :
    residual c (push c x u v).flow u v = 0 ∨ excess (push c x u v).flow u = 0 := by
  have ne := admissible_ne arc
  by_cases h : excess x.flow u ≤ residual c x.flow u v
  · right
    simp [push, excess_push, amount, min_eq_left h, ne]
  · left
    simp [push, residual_push, amount, min_eq_right (le_of_not_ge h), Ne.symm ne, ne]

def setHeight (x : State n) (u : Vertices n) (top : ℕ) : State n :=
  ⟨x.flow, fun v => if v = u then top else x.height v⟩

def relabel (c : Matrix n) (x : State n) (u : Vertices n) : State n :=
  let nearby := (List.finRange n).filter (fun v => decide (v ≠ u ∧ 0 < residual c x.flow u v))
  setHeight x u ((nearby.map x.height).min?.getD (x.height u) + 1)

theorem setHeight_valid {c : Matrix n} {s t u : Vertices n} {x : State n} {top : ℕ}
    (ok : Valid c s t x) (hu : active s t x u)
    (raise : x.height u ≤ top)
    (upper : ∀ v, v ≠ u → 0 < residual c x.flow u v → top ≤ x.height v + 1) :
    Valid c s t (setHeight x u top) := by
  rcases ok with ⟨pf,hs,ht,hcap⟩
  refine ⟨pf,?_,?_,?_⟩
  · simpa [setHeight, Ne.symm hu.1] using hs
  · simpa [setHeight, Ne.symm hu.2.1] using ht
  · intro a b edge
    change 0 < residual c x.flow a b at edge
    by_cases huA : a = u
    · subst a
      by_cases huB : b = u
      · simp [setHeight,huB]
      · simpa [setHeight,huB] using upper b huB edge
    · by_cases huB : b = u
      · subst b
        simp [setHeight,huA]
        have h := hcap a u edge
        omega
      · simpa [setHeight,huA,huB] using hcap a b edge

theorem unitRelabel_valid {c : Matrix n} {s t u : Vertices n} {x : State n}
    (ok : Valid c s t x) (hu : active s t x u)
    (blocked : ∀ v, 0 < residual c x.flow u v → x.height u ≤ x.height v) :
    Valid c s t (setHeight x u (x.height u + 1)) :=
  setHeight_valid ok hu (Nat.le_succ _) (fun v _ r => Nat.succ_le_succ (blocked v r))

theorem relabel_valid {c : Matrix n} {s t u : Vertices n} {x : State n}
    (ok : Valid c s t x) (hu : active s t x u)
    (blocked : ∀ v, 0 < residual c x.flow u v → x.height u ≤ x.height v) :
    Valid c s t (relabel c x u) ∧ x.height u < (relabel c x u).height u := by
  let nearby := (List.finRange n).filter
    (fun v => decide (v ≠ u ∧ 0 < residual c x.flow u v))
  let levels := nearby.map x.height
  have above : x.height u ≤ levels.min?.getD (x.height u) := by
    cases e : levels.min? with
    | none => simp
    | some m =>
      have mem := List.min?_mem (fun a b : ℕ =>
        (le_total a b).elim (fun h => Or.inl (min_eq_left h)) (fun h => Or.inr (min_eq_right h))) e
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact blocked _ (of_decide_eq_true (List.mem_filter.mp hv).2).2
  have bound (v : Vertices n) (ne : v ≠ u) (cap : 0 < residual c x.flow u v) :
      levels.min?.getD (x.height u) + 1 ≤ x.height v + 1 := by
    have mem : x.height v ∈ levels := List.mem_map_of_mem (by simp [nearby,ne,cap])
    exact Nat.succ_le_succ (List.min?_getD_le_of_mem mem)
  refine ⟨setHeight_valid ok hu (above.trans (Nat.le_succ _)) bound,?_⟩
  change x.height u < (setHeight x u (levels.min?.getD (x.height u) + 1)).height u
  simpa [setHeight] using Nat.lt_succ_of_le above

def initial (c : Matrix n) (s : Vertices n) : State n :=
  ⟨fun u v => if u = s ∧ v ≠ s then c u v else 0,
    fun u => if u = s then n else 0⟩

theorem initial_valid (c : Matrix n) (s t : Vertices n) (ne : s ≠ t)
    (cap : ∀ u v, 0 ≤ c u v) : Valid c s t (initial c s) := by
  refine ⟨⟨?_,?_,?_⟩,by simp [initial],by simp [initial,Ne.symm ne],?_⟩
  · intro u v
    simp only [initial]
    split <;> simp_all
  · intro u v
    simp only [initial]
    split <;> simp_all
  · intro u hu
    apply Finset.sum_nonneg
    intro v _
    by_cases h : v = s <;> simp [initial,hu,cap,h]
  · intro u v pos
    by_cases hs : u = s
    · subst u
      by_cases hv : v = s
      · simp [initial,hv]
      · simp [initial,residual,hv] at pos
    · simp [initial,hs]

end CLRS.MaximumFlow.Push
