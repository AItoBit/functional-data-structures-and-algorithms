import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Basic

namespace CLRS.DynamicProgramming.Bellman

structure Answer (α : Type*) where
  cost : ℤ
  script : List α
  deriving Repr

inductive Edge (α : Type*) where
  | stop (cost : ℤ) (action : Option α := none)
  | step (next : ℕ) (cost : ℤ) (action : α)
  deriving Repr

abbrev Graph (α : Type*) := ℕ → List (Edge α)

def prepend (w : ℤ) (a : α) (r : Answer α) : Answer α :=
  ⟨w + r.cost, a :: r.script⟩

inductive Plan (g : Graph α) : ℕ → Answer α → Prop
  | stop {i w a} : Edge.stop w a ∈ g i → Plan g i ⟨w, a.toList⟩
  | step {i j w a r} : Edge.step j w a ∈ g i → Plan g j r → Plan g i (prepend w a r)

def Descending (g : Graph α) : Prop :=
  ∀ i j w a, Edge.step j w a ∈ g i → j < i

def Best (P : Answer α → Prop) (b : Option (Answer α)) : Prop :=
  (∀ a, b = some a → P a) ∧
  (∀ a, P a → ∃ d, b = some d ∧ d.cost ≤ a.cost)

def pick (a b : Option (Answer α)) : Option (Answer α) :=
  match a, b with
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.cost ≤ b.cost then some a else some b

theorem pick_some {a b d : Option (Answer α)} (h : pick a b = d) : d = a ∨ d = b := by
  subst d
  cases a <;> cases b <;> simp only [pick]
  all_goals first | (exact Or.inl rfl) | (exact Or.inr rfl) | (split <;> simp) | simp

theorem pick_left {a : Answer α} (b : Option (Answer α)) :
    ∃ d, pick (some a) b = some d ∧ d.cost ≤ a.cost := by
  cases b with
  | none => exact ⟨a, rfl, le_refl _⟩
  | some b =>
    by_cases h : a.cost ≤ b.cost
    · exact ⟨a, by simp [pick,h], le_refl _⟩
    · exact ⟨b, by simp [pick,h], le_of_lt (lt_of_not_ge h)⟩

theorem pick_right {b : Answer α} (a : Option (Answer α)) :
    ∃ d, pick a (some b) = some d ∧ d.cost ≤ b.cost := by
  cases a with
  | none => exact ⟨b, rfl, le_refl _⟩
  | some a =>
    by_cases h : a.cost ≤ b.cost
    · exact ⟨a, by simp [pick,h], h⟩
    · exact ⟨b, by simp [pick,h], le_refl _⟩

theorem pick_best {P Q : Answer α → Prop} {a b}
    (ha : Best P a) (hb : Best Q b) : Best (fun p => P p ∨ Q p) (pick a b) := by
  constructor
  · intro p hp
    rcases pick_some hp with h|h
    · exact Or.inl (ha.1 p h.symm)
    · exact Or.inr (hb.1 p h.symm)
  · intro p hp
    rcases hp with hp|hp
    · obtain ⟨d,rfl,hd⟩ := ha.2 p hp
      obtain ⟨e,he,hed⟩ := pick_left (a := d) b
      exact ⟨e,he,hed.trans hd⟩
    · obtain ⟨d,rfl,hd⟩ := hb.2 p hp
      obtain ⟨e,he,hed⟩ := pick_right (b := d) a
      exact ⟨e,he,hed.trans hd⟩

def afforded (g : Graph α) : Edge α → Answer α → Prop
  | .stop w a, p => p = ⟨w, a.toList⟩
  | .step j w a, p => ∃ r, Plan g j r ∧ p = prepend w a r

def eval (prior : Array (Option (Answer α))) : Edge α → Option (Answer α)
  | .stop w a => some ⟨w,a.toList⟩
  | .step j w a => (prior[j]?.join).map (prepend w a)

theorem eval_best {g : Graph α} {prior : Array (Option (Answer α))}
    (e : Edge α) (h : ∀ j w a, e = .step j w a → Best (Plan g j) (prior[j]?.join)) :
    Best (afforded g e) (eval prior e) := by
  cases e with
  | stop w a =>
    exact ⟨fun _ hs => (Option.some.inj hs).symm, fun p hp => ⟨⟨w,a.toList⟩, rfl, by rw [hp]⟩⟩
  | step j w a =>
    have hj := h j w a rfl
    constructor
    · intro p hp
      obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨r, hj.1 _ hr, he.symm⟩
    · rintro p ⟨r,hr,rfl⟩
      obtain ⟨d,hd,hle⟩ := hj.2 _ hr
      exact ⟨prepend w a d, by rw [eval,hd]; rfl, Int.add_le_add_left hle _⟩

def scan (prior : Array (Option (Answer α))) : List (Edge α) → Option (Answer α)
  | [] => none
  | e::es => pick (eval prior e) (scan prior es)

theorem scan_best {g : Graph α} {prior : Array (Option (Answer α))} (es : List (Edge α))
    (h : ∀ j w a, Edge.step j w a ∈ es → Best (Plan g j) (prior[j]?.join)) :
    Best (fun p => ∃ e ∈ es, afforded g e p) (scan prior es) := by
  induction es with
  | nil => simp [Best,scan]
  | cons e es ih =>
    have hb := eval_best e (fun j w a he => h j w a (he ▸ List.mem_cons_self))
    have hr := ih (fun j w a he => h j w a (List.mem_cons_of_mem _ he))
    have hp := pick_best hb hr
    simpa only [scan, List.mem_cons, or_and_right, exists_or, exists_eq_left] using hp

theorem plan_iff (g : Graph α) (i : ℕ) (p : Answer α) :
    Plan g i p ↔ ∃ e ∈ g i, afforded g e p := by
  constructor
  · intro h
    cases h with
    | stop h => exact ⟨_,h,rfl⟩
    | step he hp => exact ⟨_,he,_,hp,rfl⟩
  · rintro ⟨e,he,hp⟩
    cases e with
    | stop w a =>
      change p = _ at hp
      subst p
      exact .stop he
    | step j w a =>
      obtain ⟨r,hr,rfl⟩ := hp
      exact .step he hr

/-- States are filled in increasing order. The table stores one cost and one shared
script handle per state. Prepending an action allocates a single list cell. -/
def table (g : Graph α) : ℕ → Array (Option (Answer α))
  | 0 => #[]
  | i+1 => let prior := table g i; prior.push (scan prior (g i))

@[simp] theorem table_size (g : Graph α) (n : ℕ) : (table g n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

theorem table_best (g : Graph α) (hd : Descending g) (n : ℕ) :
    ∀ i < n, Best (Plan g i) ((table g n)[i]?.join) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    have size := table_size g n
    by_cases his : i < n
    · have hpush (a : Option (Answer α)) :
          ((table g n).push a)[i]? = (table g n)[i]? := by
        rw [Array.getElem?_push, if_neg (by omega)]
      simpa only [table,hpush] using ih i his
    · have eq : i = n := by omega
      subst i
      have hpush (a : Option (Answer α)) :
          ((table g n).push a)[n]? = some a := by
        rw [Array.getElem?_push,size,if_pos rfl]
      simp only [table,hpush,Option.join]
      simpa only [← plan_iff] using scan_best (g n) (fun j w a h => ih j (hd n j w a h))

def solve (g : Graph α) (i : ℕ) : Option (Answer α) := (table g (i+1))[i]?.join

theorem solve_best (g : Graph α) (hd : Descending g) (i : ℕ) :
    Best (Plan g i) (solve g i) :=
  table_best g hd (i+1) i (Nat.lt_succ_self _)

theorem scan_origin {prior : Array (Option (Answer α))} {es : List (Edge α)} {p : Answer α}
    (h : scan prior es = some p) : ∃ e ∈ es, eval prior e = some p := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rcases pick_some h with he|hs
    · exact ⟨e, List.mem_cons_self, he.symm⟩
    · obtain ⟨d,hd,hit⟩ := ih hs.symm
      exact ⟨d,List.mem_cons_of_mem _ hd,hit⟩

theorem table_get (g : Graph α) (n i : ℕ) (h : i < n) :
    (table g n)[i]? = some (scan (table g i) (g i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [table,Array.getElem?_push,table_size]
    by_cases hn : i = n
    · subst i
      simp
    · rw [if_neg hn,ih (by omega)]

/-- Every retained witness is terminal or extends a retained earlier witness
by exactly one cons, so there is at most one new retained list cell per state. -/
theorem table_share (g : Graph α) (hd : Descending g) (n i : ℕ) (hi : i < n)
    (h : (table g n)[i]?.join = some p) :
    (∃ w a, Edge.stop w a ∈ g i ∧ p = ⟨w,a.toList⟩) ∨
    (∃ j w a q, Edge.step j w a ∈ g i ∧ j < i ∧
      (table g n)[j]?.join = some q ∧ p = prepend w a q) := by
  rw [table_get g n i hi] at h
  obtain ⟨e,he,hp⟩ := scan_origin h
  cases e with
  | stop w a => exact Or.inl ⟨w,a,he,(Option.some.inj hp).symm⟩
  | step j w a =>
    have hj := hd _ _ _ _ he
    obtain ⟨q,hq,hpq⟩ := Option.map_eq_some_iff.mp hp
    refine Or.inr ⟨j,w,a,q,he,hj,?_,hpq.symm⟩
    rwa [table_get g n j (hj.trans hi), ← table_get g i j hj]

def fillCharge (g : Graph α) : ℕ → ℕ
  | 0 => 0
  | i+1 => fillCharge g i + ((g i).length + 1)

theorem fillCharge_le (g : Graph α) (n d : ℕ)
    (bound : ∀ i < n, (g i).length ≤ d) : fillCharge g n ≤ n*(d+1) := by
  induction n with
  | zero => simp [fillCharge]
  | succ n ih =>
    rw [fillCharge,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => bound i (by omega))) (Nat.add_le_add_right (bound n (by omega)) 1)

end CLRS.DynamicProgramming.Bellman
