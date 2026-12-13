import Mathlib.Data.List.Basic

namespace CLRS.StringMatching.Gap

inductive Token (α : Type)
  | letter (x : α)
  | gap
  deriving DecidableEq

/-- A gap permits any list, including the empty list. This relation
describes exact expansions of the pattern. -/
inductive Expands : List (Token α) → List α → Prop
  | nil : Expands [] []
  | letter : Expands p t → Expands (.letter c :: p) (c :: t)
  | gap : Expands p t → Expands (.gap :: p) (u ++ t)

theorem Expands.append {p q : List (Token α)} {s t : List α}
    (hp : Expands p s) (hq : Expands q t) : Expands (p++q) (s++t) := by
  induction hp with
  | nil => exact hq
  | letter _ ih => exact .letter ih
  | gap _ ih => simpa [List.append_assoc] using Expands.gap ih

theorem Expands.reverse {p : List (Token α)} {t : List α}
    (h : Expands p t) : Expands p.reverse t.reverse := by
  induction h with
  | nil => exact .nil
  | letter _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.letter .nil)
  | @gap _ _ u _ ih =>
    rw [List.reverse_cons,List.reverse_append]
    exact ih.append (by simpa using Expands.gap (u:=u.reverse) Expands.nil)

/-- Accept a whole expansion followed by any unexamined suffix. -/
inductive Reach : List (Token α) → List α → Prop
  | nil : Reach [] t
  | letter : Reach p t → Reach (.letter c :: p) (c :: t)
  | gapSkip : Reach p t → Reach (.gap :: p) t
  | gapMore : Reach (.gap :: p) t → Reach (.gap :: p) (c :: t)

theorem reach_iff_expands {p : List (Token α)} {t : List α} :
    Reach p t ↔ ∃ s r, t = s ++ r ∧ Expands p s := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], _, rfl, .nil⟩
    | letter _ ih =>
      obtain ⟨s,r,rfl,hs⟩ := ih
      exact ⟨_::s,r,rfl,.letter hs⟩
    | gapSkip _ ih =>
      obtain ⟨s,r,rfl,hs⟩ := ih
      exact ⟨s,r,rfl,.gap (u:=[]) hs⟩
    | gapMore _ ih =>
      obtain ⟨s,r,rfl,hs⟩ := ih
      cases hs with
      | @gap _ _ u h => exact ⟨_::(u++_),r,rfl,.gap (u:=_::u) h⟩
  · rintro ⟨s,r,rfl,hs⟩
    induction hs with
    | nil => exact .nil
    | letter _ ih => exact .letter ih
    | @gap _ _ u _ ih =>
      rw [List.append_assoc]
      induction u with
      | nil => exact .gapSkip ih
      | cons c u hu => exact .gapMore hu

theorem reach_letter_cons {a b : α} {p : List (Token α)} {t : List α} :
    Reach (.letter a :: p) (b :: t) ↔ a=b ∧ Reach p t := by
  constructor
  · intro h
    cases h with
    | letter h => exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact .letter h

theorem reach_gap_nil {p : List (Token α)} :
    Reach (.gap :: p) [] ↔ Reach p [] := by
  constructor
  · intro h
    cases h with
    | gapSkip h => exact h
  · exact Reach.gapSkip

theorem reach_gap_cons {c : α} {p : List (Token α)} {t : List α} :
    Reach (.gap :: p) (c::t) ↔ Reach (.gap :: p) t ∨ Reach p (c::t) := by
  constructor
  · intro h
    cases h with
    | gapSkip h => exact Or.inr h
    | gapMore h => exact Or.inl h
  · exact fun h => h.elim Reach.gapMore Reach.gapSkip

/-- One Boolean per nonempty suffix of the reversed pattern. The
empty suffix always accepts because a match may start anywhere. -/
inductive State {α : Type} : List (Token α) → Type
  | nil : State []
  | cons : Bool → State p → State (a :: p)

def State.top : State p → Bool
  | .nil => true
  | .cons b _ => b

def initial : (p : List (Token α)) → State p
  | [] => .nil
  | .letter _ :: p => .cons false (initial p)
  | .gap :: p =>
    let tail := initial p
    .cons tail.top tail

/-- One left-to-right text step. The previous row tests literal
characters; a gap also reads the new value immediately to its left. -/
def transition [DecidableEq α] (c : α) : {p : List (Token α)} → State p → State p
  | [], .nil => .nil
  | .letter a :: _, .cons _ old =>
    .cons (decide (a=c) && old.top) (transition c old)
  | .gap :: _, .cons b old =>
    let tail := transition c old
    .cons (b || tail.top) tail

def State.Reflects : {p : List (Token α)} → State p → List α → Prop
  | [], .nil, _ => True
  | a::p, .cons b old, t => (b = true ↔ Reach (a::p) t) ∧ old.Reflects t

theorem State.Reflects.top_correct {p : List (Token α)} {s : State p} {t : List α}
    (h : s.Reflects t) : s.top = true ↔ Reach p t := by
  cases s with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons b old => exact h.1

theorem initial_correct (p : List (Token α)) : (initial p).Reflects [] := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases a with
    | letter c =>
      refine ⟨?_,ih⟩
      exact ⟨fun h => by contradiction,fun h => by cases h⟩
    | gap => exact ⟨ih.top_correct.trans reach_gap_nil.symm,ih⟩

theorem transition_correct [DecidableEq α] {p : List (Token α)} {s : State p} {t : List α}
    (c : α) (h : s.Reflects t) : (transition c s).Reflects (c::t) := by
  induction s with
  | nil => trivial
  | @cons p a b old ih =>
    cases a with
    | letter a =>
      refine ⟨?_, ih h.2⟩
      simpa only [Bool.and_eq_true,decide_eq_true_eq,h.2.top_correct] using
        (reach_letter_cons (a:=a) (b:=c) (p:=p) (t:=t)).symm
    | gap =>
      refine ⟨?_, ih h.2⟩
      simpa only [Bool.or_eq_true,h.1,(ih h.2).top_correct] using
        (reach_gap_cons (p:=p) (t:=t) (c:=c)).symm

/-- The state after reading the text corresponds to its reversal. -/
theorem fold_correct [DecidableEq α] {p : List (Token α)} (s : State p)
    {seen : List α} (h : s.Reflects seen) (u : List α) :
    (u.foldl (fun s c => transition c s) s).Reflects (u.reverse ++ seen) := by
  induction u generalizing s seen with
  | nil => exact h
  | cons c u ih =>
    simpa [List.reverse_cons,List.append_assoc] using ih (transition c s)
      (transition_correct c h)

def run [DecidableEq α] (p : List (Token α)) (t : List α) : Bool :=
  (t.foldl (fun s c => transition c s) (initial p.reverse)).top

theorem run_correct [DecidableEq α] (p : List (Token α)) (t : List α) :
    run p t = true ↔ Reach p.reverse t.reverse := by
  simpa [run] using (fold_correct (initial p.reverse) (initial_correct _) t).top_correct

/-- Report whether some prefix of the text reaches an accepting state. -/
def scan [DecidableEq α] {p : List (Token α)} (s : State p) : List α → Bool
  | [] => s.top
  | c :: t => s.top || scan (transition c s) t

def occurs [DecidableEq α] (p : List (Token α)) (t : List α) : Bool :=
  scan (initial p.reverse) t

theorem scan_correct [DecidableEq α] {p : List (Token α)} (s : State p)
    {seen : List α} (h : s.Reflects seen) (t : List α) :
    scan s t = true ↔ ∃ u v, t = u ++ v ∧ Reach p (u.reverse ++ seen) := by
  induction t generalizing s seen with
  | nil =>
    rw [scan,h.top_correct]
    constructor
    · intro h
      exact ⟨[],[],rfl,h⟩
    · rintro ⟨u,v,e,hu⟩
      have ez : u = [] := (List.append_eq_nil_iff.mp e.symm).1
      simpa [ez] using hu
  | cons c t ih =>
    rw [scan,Bool.or_eq_true,h.top_correct,ih _ (transition_correct c h)]
    constructor
    · rintro (accepted | ⟨u,v,rfl,accepted⟩)
      · exact ⟨[],c::t,rfl,accepted⟩
      · exact ⟨c::u,v,rfl,by simpa [List.reverse_cons,List.append_assoc] using accepted⟩
    · rintro ⟨u,v,e,accepted⟩
      cases u with
      | nil => exact Or.inl accepted
      | cons a u =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact Or.inr ⟨u,v,rfl,by simpa [List.reverse_cons,List.append_assoc] using accepted⟩

theorem occurs_reversed [DecidableEq α] (p : List (Token α)) (t : List α) :
    occurs p t = true ↔ ∃ u v, t = u ++ v ∧ Reach p.reverse u.reverse := by
  simpa [occurs] using scan_correct (initial p.reverse) (initial_correct _) t

/-- The scan accepts exactly when some contiguous factor of the
text is a literal expansion of the pattern. -/
theorem occurs_correct [DecidableEq α] (p : List (Token α)) (t : List α) :
    occurs p t = true ↔ ∃ before word after,
      t = before ++ word ++ after ∧ Expands p word := by
  rw [occurs_reversed]
  constructor
  · rintro ⟨u,v,rfl,h⟩
    obtain ⟨s,r,e,exp⟩ := reach_iff_expands.mp h
    have hu : u = r.reverse ++ s.reverse := by
      simpa using congrArg List.reverse e
    exact ⟨r.reverse,s.reverse,v,by rw [hu],by simpa using exp.reverse⟩
  · rintro ⟨l,w,r,rfl,h⟩
    refine ⟨l++w,r,rfl,reach_iff_expands.mpr ⟨w.reverse,l.reverse,?_,h.reverse⟩⟩
    exact List.reverse_append

/-- Count a Boolean update for each nonempty-pattern suffix processed in one column. -/
def columnCost : State p → ℕ
  | .nil => 0
  | .cons _ tail => columnCost tail + 1

theorem columnCost_eq (s : State p) : columnCost s = p.length := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [columnCost,ih]

def scanCost [DecidableEq α] {p : List (Token α)} (s : State p) : List α → ℕ
  | [] => 1
  | c :: t => 1 + columnCost s + scanCost (transition c s) t

theorem scanCost_eq [DecidableEq α] {p : List (Token α)} (s : State p) (t : List α) :
    scanCost s t = 1 + t.length * (p.length+1) := by
  induction t generalizing s with
  | nil => simp [scanCost]
  | cons c t ih =>
    rw [scanCost, columnCost_eq, ih, List.length_cons, Nat.succ_mul]
    omega

end CLRS.StringMatching.Gap
