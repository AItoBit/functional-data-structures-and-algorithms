import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

namespace CLRS.ShortestPaths.Bellman

structure Arc (n : ℕ) where
  src : Fin n
  dst : Fin n
  weight : ℤ
  deriving DecidableEq, Repr

abbrev Labels (n : ℕ) := Fin n → Option ℤ

def best : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def Upper (a : Option ℤ) (x : ℤ) : Prop := ∃ y, a = some y ∧ y ≤ x

@[simp] theorem upper_none (x : ℤ) : ¬Upper none x := by simp [Upper]
@[simp] theorem upper_some (y x : ℤ) : Upper (some y) x ↔ y ≤ x := by simp [Upper]

theorem upper_best (a b : Option ℤ) (x : ℤ) :
    Upper (best a b) x ↔ Upper a x ∨ Upper b x := by
  cases a <;> cases b <;> simp [best, min_le_iff]

def extend (a : Option ℤ) (w : ℤ) : Option ℤ := a.map (· + w)

theorem upper_extend (a : Option ℤ) (w x : ℤ) :
    Upper (extend a w) (x+w) ↔ Upper a x := by
  cases a <;> simp [extend]

def initial (s : Fin n) : Labels n :=
  fun v => if s = v then some 0 else none

def relax (d : Labels n) (e : Arc n) : Labels n :=
  fun v => if v = e.dst then best (d v) (extend (d e.src) e.weight) else d v

def pass (es : List (Arc n)) (d : Labels n) : Labels n := es.foldl relax d

def labels (es : List (Arc n)) (s : Fin n) : ℕ → Labels n
  | 0 => initial s
  | k+1 => pass es (labels es s k)

def improves (d : Labels n) (e : Arc n) : Bool :=
  decide (relax d e e.dst ≠ d e.dst)

/-- The main CLRS run performs exactly n−1 scans and one final edge check. -/
def run (es : List (Arc n)) (s : Fin n) : Labels n × Bool :=
  let d := labels es s (n-1)
  (d, !(es.any (improves d)))

inductive Walk (es : List (Arc n)) (s : Fin n) : Fin n → ℤ → ℕ → Prop
  | zero : Walk es s s 0 0
  | step {e : Arc n} {c : ℤ} {k : ℕ} : e ∈ es →
      Walk es s e.src c k → Walk es s e.dst (c+e.weight) (k+1)

def Sound (es : List (Arc n)) (s : Fin n) (d : Labels n) : Prop :=
  ∀ v c, d v = some c → ∃ k, Walk es s v c k

theorem init_sound (es : List (Arc n)) (s : Fin n) : Sound es s (initial s) := by
  intro v c h
  by_cases e : s = v
  · subst v
    simp [initial] at h
    subst c
    exact ⟨0,.zero⟩
  · simp [initial,e] at h

theorem best_value {a b : Option ℤ} {x : ℤ} (h : best a b = some x) :
    a = some x ∨ b = some x := by
  cases a <;> cases b <;> simp_all [best, min_def] <;> split at h <;> simp_all

theorem relax_sound {es : List (Arc n)} {s : Fin n} {d : Labels n}
    (h : Sound es s d) {e : Arc n} (em : e ∈ es) :
    Sound es s (relax d e) := by
  intro v c eq
  by_cases eqv : v = e.dst
  · subst v
    simp only [relax, if_pos rfl] at eq
    rcases best_value eq with q | q
    · exact h _ _ q
    · cases z : d e.src with
      | none => simp [extend,z] at q
      | some a =>
        simp [extend,z] at q
        subst c
        obtain ⟨k,p⟩ := h _ _ z
        exact ⟨k+1,.step em p⟩
  · rw [relax,if_neg eqv] at eq
    exact h _ _ eq

theorem fold_sound {es xs : List (Arc n)} {s : Fin n} {d : Labels n}
    (sub : ∀ e ∈ xs, e ∈ es) (h : Sound es s d) :
    Sound es s (pass xs d) := by
  induction xs generalizing d with
  | nil => exact h
  | cons e xs ih =>
    exact ih (fun a z => sub a (by simp [z])) (relax_sound h (sub e (by simp)))

theorem labels_sound (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    Sound es s (labels es s k) := by
  induction k with
  | zero => exact init_sound es s
  | succ k ih => exact fold_sound (fun _ x => x) ih

theorem relax_upper (d : Labels n) (e : Arc n) (v : Fin n) (c : ℤ)
    (h : Upper (d v) c) : Upper (relax d e v) c := by
  by_cases eq : v = e.dst
  · rw [relax,if_pos eq]
    exact (upper_best _ _ _).mpr (.inl h)
  · simpa [relax,eq] using h

theorem pass_upper (es : List (Arc n)) (d : Labels n) (v : Fin n) (c : ℤ)
    (h : Upper (d v) c) : Upper (pass es d v) c := by
  induction es generalizing d with
  | nil => exact h
  | cons e es ih => exact ih _ (relax_upper _ e _ _ h)

theorem pass_edge (es : List (Arc n)) (d : Labels n) (e : Arc n) (c : ℤ)
    (mem : e ∈ es) (h : Upper (d e.src) c) :
    Upper (pass es d e.dst) (c+e.weight) := by
  induction es generalizing d with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · refine pass_upper as (relax d e) e.dst (c+e.weight) ?_
      change Upper (relax d e e.dst) (c+e.weight)
      rw [relax, if_pos rfl]
      exact (upper_best _ _ _).2 (.inr ((upper_extend _ _ _).2 h))
    · exact ih _ m (relax_upper _ _ _ _ h)

theorem source_upper (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    Upper (labels es s k s) 0 := by
  induction k with
  | zero => simp [labels,initial]
  | succ k ih => exact pass_upper es _ _ _ ih

theorem bounded_walk_upper {es : List (Arc n)} {s t : Fin n} {c : ℤ} {k : ℕ}
    (p : Walk es s t c k) (budget : ℕ) (b : k ≤ budget) :
    Upper (labels es s budget t) c := by
  induction p generalizing budget with
  | zero => exact source_upper es s budget
  | @step e c k mem walk ih =>
    cases budget with
    | zero => omega
    | succ j => exact pass_edge es _ _ _ mem (ih j (by omega))

def Stable (es : List (Arc n)) (d : Labels n) : Prop :=
  ∀ e ∈ es, ∀ c, Upper (d e.src) c → Upper (d e.dst) (c+e.weight)

theorem check_stable (es : List (Arc n)) (d : Labels n) :
    (!(es.any (improves d))) = true → Stable es d := by
  intro h e em c src
  have hn : es.any (improves d) = false := by simpa using h
  have no : improves d e = false := by
    by_contra h'
    have htrue : improves d e = true := Bool.eq_true_of_not_eq_false h'
    have e' : es.any (improves d) = true := List.any_eq_true.mpr ⟨e,em,htrue⟩
    simp [hn] at e'
  have eq : relax d e e.dst = d e.dst := by simpa [improves] using no
  rw [← eq,relax,if_pos rfl]
  exact (upper_best _ _ _).2 (.inr ((upper_extend _ _ _).2 src))

theorem stable_bound {es : List (Arc n)} {s t : Fin n} {d : Labels n}
    (h : Stable es d) (hs : Upper (d s) 0) {c : ℤ} {k : ℕ}
    (walk : Walk es s t c k) : Upper (d t) c := by
  induction walk with
  | zero => exact hs
  | step m _ ih => exact h _ m _ ih

/-- On success, every returned finite value is attained and minimizes all
walk weights; infinity is equivalent to unreachability. -/
theorem success_exact (es : List (Arc n)) (s v : Fin n) (ok : (run es s).2 = true) :
    (∀ a, (run es s).1 v = some a →
      (∃ k, Walk es s v a k) ∧ (∀ c k, Walk es s v c k → a ≤ c)) ∧
    ((run es s).1 v = none ↔ ¬ (∃ c k, Walk es s v c k)) := by
  have st := check_stable es (labels es s (n-1)) ok
  have low {c k} (h : Walk es s v c k) := stable_bound st (source_upper es s (n-1)) h
  have hs := labels_sound es s (n-1)
  refine ⟨?_,?_⟩
  · intro a ha
    change labels es s (n-1) v = some a at ha
    exact ⟨hs _ _ ha,fun c k w => by simpa [ha] using low w⟩
  · constructor
    · rintro e ⟨c,k,p⟩
      have q := low p
      change labels es s (n-1) v = none at e
      simpa [e] using q
    · intro h
      cases eq : labels es s (n-1) v with
      | none => exact eq
      | some a =>
        obtain ⟨k,w⟩ := hs _ _ eq
        exact (h ⟨a,k,w⟩).elim

end CLRS.ShortestPaths.Bellman
