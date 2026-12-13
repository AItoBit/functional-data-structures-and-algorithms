import AllPairs.Closure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

namespace CLRS.AllPairs.Closure

def addArc [DecidableEq α] (g : Relation α) (p q : α) : Relation α :=
  fun i j => g i j || decide (i=p ∧ j=q)

/-- The inserted arc is needed at most once in a reachability witness. -/
theorem reach_addArc [DecidableEq α] (g : Relation α) (p q a b : α) :
    Reach (addArc g p q) a b ↔ Reach g a b ∨ (Reach g a p ∧ Reach g q b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl (.refl _)
    | arc e =>
      simp only [addArc,Bool.or_eq_true,decide_eq_true_eq] at e
      rcases e with e | ⟨rfl,rfl⟩
      · exact .inl (.arc e)
      · exact .inr ⟨.refl _,.refl _⟩
    | trans _ _ il ir =>
      rcases il with l | ⟨l,m⟩ <;> rcases ir with r | ⟨s,r⟩
      · exact .inl (.trans l r)
      · exact .inr ⟨.trans l s,r⟩
      · exact .inr ⟨l,.trans m r⟩
      · exact .inr ⟨l,r⟩
  · have emb {a b} (h : Reach g a b) : Reach (addArc g p q) a b := by
      induction h with
      | refl a => exact .refl a
      | arc e => exact .arc (by simp [addArc,e])
      | trans _ _ l r => exact .trans l r
    rintro (h | ⟨l,r⟩)
    · exact emb h
    · exact .trans (emb l) (.trans (.arc (by simp [addArc])) (emb r))

def active (d : Matrix n) (p q i : Fin n) : Bool := view d i p && !(view d i q)

/-- Reuse an existing row unless the source newly reaches the destination
of the inserted arc. Only active rows perform a full row update. -/
def insert (d : Matrix n) (p q : Fin n) : Matrix n :=
  Vector.ofFn fun i =>
    if active d p q i then Vector.ofFn fun j => view d i j || view d q j
    else d.get i

def Represents {n} (g : Relation (Fin n)) (d : Matrix n) : Prop :=
  ∀ i j, view d i j = true ↔ Reach g i j

theorem insert_view (d : Matrix n) (p q i j : Fin n) :
    view (insert d p q) i j =
      if active d p q i then view d i j || view d q j else view d i j := by
  simp only [view,insert,Vector.get,Vector.getElem_ofFn]
  by_cases h : active d p q i = true <;> simp [h,view,Vector.get]

theorem insert_correct {g : Relation (Fin n)} {d : Matrix n} (s : Represents g d)
    (p q : Fin n) : Represents (addArc g p q) (insert d p q) := by
  intro i j
  rw [insert_view,reach_addArc]
  by_cases a : active d p q i = true
  · have ap : view d i p = true := (Bool.and_eq_true_iff.mp a).1
    simp [a,(s i p).mp ap,s i j,s q j]
  · have no : ¬ Reach g i p ∨ Reach g i q := by
      by_cases h : view d i p = true
      · right
        apply (s i q).mp
        cases e : view d i q
        · simp [active,h,e] at a
        · rfl
      · exact .inl fun p => h ((s i _).mpr p)
    rw [if_neg a,s]
    constructor
    · exact Or.inl
    · rintro (h | ⟨l,r⟩)
      · exact h
      · exact no.elim (fun h => (h l).elim) (fun h => .trans h r)

def rowCount (d : Matrix n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => view d i j = true).card

def population (d : Matrix n) : ℕ := ∑ i, rowCount d i

def activeRows (d : Matrix n) (p q : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => active d p q i = true

/-- Count a test per row and a complete vertex scan for every active row. -/
def insertWork (d : Matrix n) (p q : Fin n) : ℕ := n + n*(activeRows d p q).card

theorem row_growth (d : Matrix n) (p q i : Fin n) (diag : view d q q = true) :
    rowCount d i + (if i ∈ activeRows d p q then 1 else 0) ≤ rowCount (insert d p q) i := by
  unfold rowCount
  have sub : (Finset.univ.filter fun j => view d i j = true) ⊆
      (Finset.univ.filter fun j => view (insert d p q) i j = true) := by
    intro j h
    have e := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [insert_view,e]⟩
  by_cases a : active d p q i = true
  · have old : view d i q = false := by
      have hh := (Bool.and_eq_true_iff.mp a).2
      cases h : view d i q <;> simp_all
    have diff : ¬ (Finset.univ.filter fun j => view d i j = true) =
        (Finset.univ.filter fun j => view (insert d p q) i j = true) := by
      intro h
      have m : q ∈ (Finset.univ.filter fun j => view (insert d p q) i j = true) := by
        simp [insert_view,a,diag]
      rw [← h] at m
      simp [old] at m
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,diff⟩)
    simpa [activeRows,a] using Nat.succ_le_of_lt lt
  · simpa [activeRows,a] using Finset.card_le_card sub

theorem population_growth (d : Matrix n) (p q : Fin n) (diag : view d q q = true) :
    population d + (activeRows d p q).card ≤ population (insert d p q) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row_growth d p q i diag)
  simpa [population,Finset.sum_add_distrib,Finset.sum_ite] using h

theorem population_bound (d : Matrix n) : population d ≤ n*n := by
  unfold population
  calc
    _ ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun i _ => by
      unfold rowCount
      simpa using Finset.card_filter_le (s:=(Finset.univ : Finset (Fin n))) (p:=fun j => view d i j = true)
    _ = _ := by simp

def init (n : ℕ) : Matrix n := tabulate fun i j => decide (i=j)

theorem init_spec (n : ℕ) : Represents (fun (_ _ : Fin n) => false) (init n) := by
  intro i j
  simp only [init,view_tabulate,decide_eq_true_eq]
  constructor
  · rintro rfl
    exact .refl _
  · intro h
    induction h with
    | refl => rfl
    | arc x => contradiction
    | trans _ _ ia ib => exact ia.trans ib

def schedule (d : Matrix n) : List (Fin n × Fin n) → Matrix n × ℕ
  | [] => (d,0)
  | (p,q)::es =>
    let (a,t) := schedule (insert d p q) es
    (a,insertWork d p q+t)

theorem insert_refl (d : Matrix n) (p q : Fin n) (h : ∀ i, view d i i = true) :
    ∀ i, view (insert d p q) i i = true := by
  intro i
  simp [insert_view,h]

/-- Every active row adds at least one new true cell. The work bound
telescopes over the insertion sequence. -/
theorem schedule_bound (d : Matrix n) (es : List (Fin n × Fin n))
    (diag : ∀ i, view d i i = true) :
    (schedule d es).2 + n*population d ≤
      n*es.length + n*population (schedule d es).1 := by
  induction es generalizing d with
  | nil => simp [schedule]
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    have step := Nat.mul_le_mul_left n (population_growth d p q (diag q))
    rw [Nat.mul_add] at step
    have h := ih (insert d p q) (insert_refl d p q diag)
    simp only [schedule,insertWork,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem schedule_cubic (es : List (Fin n × Fin n)) (distinct : es.Nodup) :
    (schedule (init n) es).2 ≤ 2*n*(n*n) := by
  have h := schedule_bound (init n) es (by intro i; simp [init])
  have len : es.length ≤ n*n := by
    rw [← List.toFinset_card_of_nodup distinct]
    simpa using Finset.card_le_univ es.toFinset
  have e := Nat.mul_le_mul_left n len
  have f := Nat.mul_le_mul_left n (population_bound (schedule (init n) es).1)
  have eq : 2*n*(n*n) = n*(n*n) + n*(n*n) := by
    rw [Nat.mul_assoc 2, Nat.two_mul]
  omega

/-- The graph after adding each edge in order. -/
def addSchedule (g : Relation (Fin n)) (es : List (Fin n × Fin n)) : Relation (Fin n) :=
  es.foldl (fun g (a,b) => addArc g a b) g

theorem schedule_correct (g : Relation (Fin n)) (d : Matrix n)
    (ok : Represents g d) (es : List (Fin n × Fin n)) :
    Represents (addSchedule g es) (schedule d es).1 := by
  induction es generalizing g d with
  | nil => exact ok
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    exact ih _ _ (insert_correct ok p q)

end CLRS.AllPairs.Closure
