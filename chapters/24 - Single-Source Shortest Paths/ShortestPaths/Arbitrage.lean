import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange

namespace CLRS.ShortestPaths.Arbitrage

/-- The reduction is over exact real rates with strict positivity. -/
theorem logarithmic_reduction (rates : List ℝ) (positive : ∀ a ∈ rates, 0 < a) :
    1 < rates.prod ↔ (rates.map fun a => -Real.log a).sum < 0 := by
  have formula (ls : List ℝ) (h : ∀ a ∈ ls, 0 < a) :
      0 < ls.prod ∧ Real.log ls.prod = -(ls.map fun a => -Real.log a).sum := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      have ha := h a (by simp)
      obtain ⟨prod,logs⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      refine ⟨mul_pos ha prod,?_⟩
      simp only [List.prod_cons,List.map_cons,List.sum_cons]
      rw [Real.log_mul (ne_of_gt ha) (ne_of_gt prod),logs,neg_add,neg_neg]
  obtain ⟨prod,log⟩ := formula rates positive
  rw [← Real.log_pos_iff prod.le,log]
  exact (neg_pos : 0 < -(rates.map fun a => -Real.log a).sum ↔ (rates.map fun a => -Real.log a).sum < 0)

inductive Walk (r : V → V → ℚ) : V → V → List V → ℚ → Prop
  | nil (u) : Walk r u u [] 1
  | cons {u z v vs p} : Walk r z v vs p → Walk r u v (z::vs) (r u z*p)

theorem Walk.positive {r : V → V → ℚ} (rates : ∀ u v, 0 < r u v)
    {u v vs p} (w : Walk r u v vs p) : 0 < p := by
  induction w with
  | nil => decide
  | cons _ ih => exact mul_pos (rates _ _) ih

theorem Walk.endpoint {r : V → V → ℚ} {u v vs p} (w : Walk r u v vs p) :
    v ∈ u::vs := by
  induction w with
  | nil => simp
  | cons _ ih => exact List.mem_cons_of_mem _ ih

theorem Walk.split {r : V → V → ℚ} {u v vs p} (w : Walk r u v vs p)
    (a : V) (atA : a ∈ u::vs) :
    ∃ (ps qs : List V) (b c : ℚ), Walk r u a ps b ∧ Walk r a v qs c ∧
      vs = ps++qs ∧ p = b*c := by
  induction w with
  | nil u =>
    simp at atA
    subst a
    exact ⟨[],[],1,1,.nil _,.nil _,rfl,by simp⟩
  | @cons u z v vs p tail ih =>
    rcases List.mem_cons.mp atA with rfl | hm
    · exact ⟨[],_,1,_,.nil _,.cons tail,rfl,by simp⟩
    · obtain ⟨ps,qs,b,d,p,q,e,f⟩ := ih hm
      exact ⟨z::ps,qs,r u z*b,d,.cons p,q,by simp [e],by rw [f,mul_assoc]⟩

theorem Walk.shorten [DecidableEq V] [Fintype V] {r : V → V → ℚ}
    (rates : ∀ u v, 0 < r u v)
    (bounded : ∀ u vs p, Walk r u u vs p → vs.length ≤ Fintype.card V → p ≤ 1)
    {u v vs p} (w : Walk r u v vs p) :
    ∃ ts q, Walk r u v ts q ∧ (u::ts).Nodup ∧ p ≤ q := by
  induction w with
  | nil u => exact ⟨[],1,.nil _,by simp,le_rfl⟩
  | @cons u z v vs p tail ih =>
    obtain ⟨ts,k,path,nd,hk⟩ := ih
    by_cases duplicate : u ∈ z::ts
    · obtain ⟨ps,qs,b,d,w₁,w₂,e,f⟩ := path.split u duplicate
      have cp : Walk r u u (z::ps) (r u z*b) := .cons w₁
      have len : (z::ps).length ≤ Fintype.card V := by
        have ub := Finset.card_le_univ (z::ts).toFinset
        rw [List.toFinset_card_of_nodup nd] at ub
        simp only [e,List.length_cons,List.length_append] at ub ⊢
        omega
      have h := bounded _ _ _ cp len
      have fresh : (u::qs).Nodup := by
        cases ps with
        | nil =>
          have eq : z = u := by cases w₁; rfl
          simpa [e,eq] using nd
        | cons a ps =>
          have append : (z::a::ps ++ qs).Nodup := by
            simpa only [e,List.cons_append] using nd
          have last_mem : u ∈ a::ps := by
            cases w₁ with
            | cons tail => exact tail.endpoint
          have pref := List.nodup_append.mp append
          exact List.nodup_cons.mpr ⟨fun hm =>
            (List.disjoint_left.mp pref.2.2 (List.mem_cons_of_mem _ last_mem) hm),pref.2.1⟩
      refine ⟨qs,d,w₂,fresh,?_⟩
      calc
        r u z*p ≤ r u z*k := mul_le_mul_of_nonneg_left hk (rates _ _).le
        _ = (r u z*b)*d := by rw [f,mul_assoc]
        _ ≤ 1*d := mul_le_mul_of_nonneg_right h (w₂.positive rates).le
        _ = d := one_mul _
    · exact ⟨z::ts,r u z*k,.cons path,List.nodup_cons.mpr ⟨duplicate,nd⟩,
        mul_le_mul_of_nonneg_left hk (rates _ _).le⟩

/-- Bounded search is complete even if the original profitable itinerary
repeats a currency arbitrarily many times. -/
theorem bounded_detection [DecidableEq V] [Fintype V] {r : V → V → ℚ}
    (rates : ∀ u v, 0 < r u v) :
    (∃ u vs p, Walk r u u vs p ∧ 1 < p) ↔
      ∃ u vs p, Walk r u u vs p ∧ vs.length ≤ Fintype.card V ∧ 1 < p := by
  constructor
  · intro ⟨u,vs,p,w,profit⟩
    by_contra! h
    have bounded (u : V) (vs : List V) (q : ℚ) (w : Walk r u u vs q)
        (len : vs.length ≤ Fintype.card V) : q ≤ 1 := h u vs q w len
    obtain ⟨ts,q,tight,nd,hpq⟩ := w.shorten rates bounded
    cases ts with
    | nil => cases tight; exact (not_lt_of_ge hpq) profit
    | cons z zs =>
      have hm : u ∈ z::zs := by cases tight with | cons tail => exact tail.endpoint
      exact ((List.nodup_cons.mp nd).1 hm).elim
  · rintro ⟨u,vs,p,w,_,profit⟩
    exact ⟨u,vs,p,w,profit⟩


abbrev Candidate (n : ℕ) := ℚ × List (Fin n)

def better (a b : Option (Candidate n)) : Option (Candidate n) :=
  match a,b with
  | none, b => b
  | a, none => a
  | some x, some y => if x.1 ≤ y.1 then some y else some x

theorem better_value (a b : Option (Candidate n)) {p : Candidate n} (h : better a b = some p) :
    a = some p ∨ b = some p := by
  cases a with
  | none => cases b <;> exact .inr h
  | some a =>
    cases b with
    | none => exact .inl h
    | some b =>
      simp only [better] at h
      split at h
      · exact .inr h
      · exact .inl h

def Upper (a : Option (Candidate n)) (w : ℚ) : Prop :=
  ∃ q, a = some q ∧ w ≤ q.1

theorem better_upper (a b : Option (Candidate n)) (w : ℚ) :
    Upper (better a b) w ↔ Upper a w ∨ Upper b w := by
  cases a with
  | none => simp [better,Upper]
  | some x =>
    cases b with
    | none => simp [better,Upper]
    | some y =>
      have one (q : Candidate n) : Upper (some q) w ↔ w ≤ q.1 := by
        constructor
        · rintro ⟨p,h,le⟩
          cases h
          exact le
        · intro h
          exact ⟨q,rfl,h⟩
      simp only [better, one]
      split
      · rename_i h
        rw [one]
        exact ⟨Or.inr,fun ha => ha.elim (fun h' => h'.trans h) id⟩
      · rename_i h
        rw [one]
        exact ⟨Or.inl,fun ha => ha.elim id (fun h' => h'.trans (le_of_not_ge h))⟩

def choose (xs : List (Option (Candidate n))) : Option (Candidate n) :=
  xs.foldr better none

theorem choose_value {xs : List (Option (Candidate n))} {p : Candidate n}
    (h : choose xs = some p) : some p ∈ xs := by
  induction xs with
  | nil => simp [choose] at h
  | cons a as ih =>
    rcases better_value a (choose as) h with ha | hb
    · exact List.mem_cons.mpr (.inl ha.symm)
    · exact List.mem_cons_of_mem _ (ih hb)

theorem choose_upper (xs : List (Option (Candidate n))) (w : ℚ) :
    Upper (choose xs) w ↔ ∃ a ∈ xs, Upper a w := by
  induction xs with
  | nil => simp [choose,Upper]
  | cons a as ih =>
    change Upper (better a (choose as)) w ↔ _
    rw [better_upper,ih]
    constructor
    · rintro (found | ⟨b,hb,hit⟩)
      · exact ⟨a,List.mem_cons_self,found⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,hit⟩
    · rintro ⟨b,hm,hit⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl hit
      · exact .inr ⟨b,hm,hit⟩

def initial (target u : Fin n) : Option (Candidate n) :=
  if u = target then some (1,[]) else none

/-- Bounded maximum-product dynamic programming, retaining a path per entry.
Rows are shared: a lookup in a row is an indexed vector access. -/
def table (r : Fin n → Fin n → ℚ) (target : Fin n) : ℕ → Vector (Option (Candidate n)) n
  | 0 => Vector.ofFn (initial target)
  | k+1 =>
    let prev := table r target k
    Vector.ofFn fun u =>
      choose (initial target u :: (List.finRange n).map fun v =>
        (prev.get v).map fun (p,vs) => (r u v*p,v::vs))

@[simp] theorem vector_ofFn_get (f : Fin n → A) (v : Fin n) : (Vector.ofFn f).get v = f v := by
  simp [Vector.get]

theorem table_sound (r : Fin n → Fin n → ℚ) (target : Fin n) (k : ℕ) (u : Fin n)
    (out : Candidate n) (h : (table r target k).get u = some out) :
    Walk r u target out.2 out.1 ∧ out.2.length ≤ k := by
  induction k generalizing u out with
  | zero =>
    simp [table,initial] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.nil _,le_rfl⟩
  | succ k ih =>
    simp only [table,vector_ofFn_get] at h
    have mem := choose_value h
    rcases List.mem_cons.mp mem with hInit | other
    · symm at hInit
      simp only [initial] at hInit
      split at hInit
      · rename_i hu
        cases hInit
        subst u
        exact ⟨.nil _,Nat.zero_le _⟩
      · contradiction
    · obtain ⟨v,_,eq⟩ := List.mem_map.mp other
      cases ev : (table r target k).get v with
      | none => simp [ev] at eq
      | some p =>
        rw [ev] at eq
        change some (r u v*p.1,v::p.2) = some out at eq
        have eq := Option.some.inj eq
        subst out
        obtain ⟨walk,len⟩ := ih v p ev
        exact ⟨.cons walk,by simp; omega⟩

theorem table_complete (r : Fin n → Fin n → ℚ) (positive : ∀ u v, 0 < r u v)
    {target u : Fin n} {vs : List (Fin n)} {p : ℚ} (w : Walk r u target vs p)
    (k : ℕ) (h : vs.length ≤ k) : Upper ((table r target k).get u) p := by
  induction w generalizing k with
  | nil u =>
    cases k with
    | zero => simp [table,initial,Upper]
    | succ k =>
      simp only [table,vector_ofFn_get,choose_upper]
      refine ⟨some (1,[]),?_,?_⟩ <;> simp [initial,Upper]
  | @cons u z v vs p tail ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have len : vs.length ≤ k := by simp at h; omega
      obtain ⟨⟨q,qs⟩,e,ub⟩ := ih k len
      simp only [table,vector_ofFn_get,choose_upper]
      refine ⟨some (r u z*q,z::qs),?_,?_⟩
      · apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨z,List.mem_finRange z,by simp [e]⟩
      · exact ⟨_,rfl,mul_le_mul_of_nonneg_left ub (positive _ _).le⟩

def profitable (r : Fin n → Fin n → ℚ) (v : Fin n) : Option (Candidate n) :=
  ((table r v n).get v).filter fun p => decide (1 < p.1)

/-- Inspect one dynamic-programming table per possible first currency,
returning the first witness. -/
def find (r : Fin n → Fin n → ℚ) : Option (Fin n × Candidate n) :=
  (List.finRange n).findSome? (fun v => (profitable r v).map fun p => (v,p))

theorem find_sound (r : Fin n → Fin n → ℚ) {v : Fin n} {out : Candidate n}
    (h : find r = some (v,out)) :
    Walk r v v out.2 out.1 ∧ out.2.length ≤ n ∧ 1 < out.1 := by
  obtain ⟨u,_,e⟩ := List.exists_of_findSome?_eq_some h
  cases ep : profitable r u with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    unfold profitable at ep
    have eq := Option.filter_eq_some.mp ep
    obtain ⟨walk,len⟩ := table_sound r v n v out eq.1
    exact ⟨walk,len,of_decide_eq_true eq.2⟩

theorem find_complete (r : Fin n → Fin n → ℚ) (positive : ∀ u v, 0 < r u v)
    (gain : ∃ v vs p, Walk r v v vs p ∧ 1 < p) :
    ∃ v out, find r = some (v,out) := by
  obtain ⟨v,vs,p,w,len,profit⟩ := (bounded_detection positive).mp gain
  obtain ⟨out,h,g⟩ := table_complete r positive w n (by simpa using len)
  have ex : profitable r v = some out := by
    unfold profitable
    rw [h]
    simp [profit.trans_le g]
  have present : (find r).isSome = true := by
    apply List.findSome?_isSome_iff.mpr
    exact ⟨v,List.mem_finRange v,by simp [ex]⟩
  cases eq : find r with
  | none => simp [eq] at present
  | some p => exact ⟨p.1,p.2,rfl⟩

/-- Number of candidate arcs in the displayed implementation, excluding
the cost of exact rational arithmetic and path materialization. -/
def arithmeticBudget (n : ℕ) : ℕ := n * n * n * n

def bookRates (u v : Fin 3) : ℚ :=
  if u = 0 ∧ v = 1 then 49
  else if u = 1 ∧ v = 2 then 2
  else if u = 2 ∧ v = 0 then 107/10000
  else if u = 1 ∧ v = 0 then 1/49
  else if u = 2 ∧ v = 1 then 1/2
  else if u = 0 ∧ v = 2 then 10000/107
  else 1

#eval find bookRates

end CLRS.ShortestPaths.Arbitrage
