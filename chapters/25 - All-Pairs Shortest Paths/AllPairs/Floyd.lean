import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Int.Basic

namespace CLRS.AllPairs.Floyd

abbrev Weights (α : Type) := α → α → Option ℤ

/-- Missing distances are positive infinity. -/
def plus : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (a+b)
  | _, _ => none

def least : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def AtMost (d : Option ℤ) (b : ℤ) : Prop := ∃ x, d = some x ∧ x ≤ b

theorem atMost_least (a c : Option ℤ) (b : ℤ) :
    AtMost (least a c) b ↔ AtMost a b ∨ AtMost c b := by
  cases a <;> cases c <;> simp [AtMost,least]

theorem atMost_plus (a c : Option ℤ) (b : ℤ) :
    AtMost (plus a c) b ↔ ∃ x y, AtMost a x ∧ AtMost c y ∧ x+y ≤ b := by
  cases a <;> cases c <;> simp [AtMost,plus]
  rename_i a c
  constructor
  · intro h
    exact ⟨a,le_rfl,c,le_rfl,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    omega

inductive Walk (w : Weights α) : α → α → ℤ → Prop
  | empty (a : α) : Walk w a a 0
  | edge : w a b = some d → Walk w a b d
  | comp : Walk w a k x → Walk w k b y → Walk w a b (x+y)

def NoNegativeClosed (w : Weights α) : Prop := ∀ a d, Walk w a a d → 0 ≤ d

/-- Weighted walks with intermediate vertices drawn from a supplied list.
The two premises of `comp` meet at a permitted intermediate vertex. -/
inductive Via (w : Weights α) (ps : List α) : α → α → ℤ → Prop
  | empty (a : α) : Via w ps a a 0
  | edge : w a b = some d → Via w ps a b d
  | comp : k ∈ ps → Via w ps a k x → Via w ps k b y → Via w ps a b (x+y)

theorem Via.walk {w : Weights α} {ps : List α} {a b d} (h : Via w ps a b d) :
    Walk w a b d := by
  induction h with
  | empty a => exact .empty a
  | edge h => exact .edge h
  | comp _ _ _ l r => exact .comp l r

theorem Via.mono {w : Weights α} {ps qs : List α} {a b d} (h : Via w ps a b d)
    (incl : ∀ k ∈ ps, k ∈ qs) : Via w qs a b d := by
  induction h with
  | empty a => exact .empty a
  | edge h => exact .edge h
  | comp k _ _ l r => exact .comp (incl _ k) l r

theorem Walk.admissible {w : Weights (Fin n)} {a b d} (p : Walk w a b d) :
    Via w (List.finRange n) a b d := by
  induction p with
  | empty a => exact .empty a
  | edge h => exact .edge h
  | comp _ _ l r => exact .comp (List.mem_finRange _) l r

def Lower (w : Weights α) (ps : List α) (a b : α) (d : ℤ) : Prop :=
  ∃ x, Via w ps a b x ∧ x ≤ d

/-- The pivot decomposition removes any repeated occurrences of the new
pivot by dropping nonnegative closed pieces. -/
theorem pivot_normalize {w : Weights α} {ps : List α} {k a b d}
    (nonneg : ∀ c, Via w ps k k c → 0 ≤ c) (p : Via w (k::ps) a b d) :
    Lower w ps a b d ∨ ∃ l r, Via w ps a k l ∧ Via w ps k b r ∧ l+r ≤ d := by
  induction p with
  | empty a => exact .inl ⟨0,.empty a,le_rfl⟩
  | edge h => exact .inl ⟨_,.edge h,le_rfl⟩
  | @comp k' a x b y hm _ _ il ir =>
    rcases List.mem_cons.mp hm with hm | hm
    · subst k'
      right
      obtain ⟨l,pl,hl⟩ : ∃ l, Via w ps a k l ∧ l ≤ x := by
        rcases il with ⟨l,pl,hl⟩ | ⟨l,r,pl,pr,h⟩
        · exact ⟨l,pl,hl⟩
        · exact ⟨l,pl,by have := nonneg r pr; omega⟩
      obtain ⟨r,pr,hr⟩ : ∃ r, Via w ps k b r ∧ r ≤ y := by
        rcases ir with ⟨r,pr,hr⟩ | ⟨l,r,pl,pr,h⟩
        · exact ⟨r,pr,hr⟩
        · exact ⟨r,pr,by have := nonneg l pl; omega⟩
      exact ⟨l,r,pl,pr,by omega⟩
    · rcases il with ⟨l,pl,hl⟩ | ⟨l,t,pl,pt,hl⟩ <;>
        rcases ir with ⟨r,pr,hr⟩ | ⟨s,r,pp,pr,hr⟩
      · exact .inl ⟨l+r,.comp hm pl pr,by omega⟩
      · exact .inr ⟨l+s,r,.comp hm pl pp,pr,by omega⟩
      · exact .inr ⟨l,t+r,pl,.comp hm pt pr,by omega⟩
      · have pos := nonneg (t+s) (Via.comp hm pt pp)
        exact .inr ⟨l,r,pl,pr,by omega⟩

theorem lower_pivot {w : Weights α} (ps : List α) (k a b : α) (d : ℤ)
    (nonneg : ∀ c, Via w ps k k c → 0 ≤ c) :
    Lower w (k::ps) a b d ↔
      Lower w ps a b d ∨ ∃ x y, Lower w ps a k x ∧ Lower w ps k b y ∧ x+y ≤ d := by
  constructor
  · rintro ⟨t,p,ht⟩
    rcases pivot_normalize nonneg p with ⟨x,hx,h⟩ | ⟨l,r,pl,pr,h⟩
    · exact .inl ⟨x,hx,h.trans ht⟩
    · exact .inr ⟨l,r,⟨l,pl,le_rfl⟩,⟨r,pr,le_rfl⟩,h.trans ht⟩
  · have emb {a b t} (p : Via w ps a b t) : Via w (k::ps) a b t :=
      p.mono (fun _ hm => List.mem_cons_of_mem _ hm)
    rintro (⟨t,p,h⟩ | ⟨x,y,⟨l,pl,hl⟩,⟨r,pr,hr⟩,h⟩)
    · exact ⟨t,emb p,h⟩
    · exact ⟨l+r,.comp (by simp) (emb pl) (emb pr),by omega⟩

def initial [DecidableEq α] (w : Weights α) (a b : α) : Option ℤ :=
  least (if a=b then some 0 else none) (w a b)

def pivot (k : α) (d : Weights α) : Weights α := fun a b =>
  least (d a b) (plus (d a k) (d k b))

/-- Right fold processes pivots from the end of the supplied list. -/
def recurrence [DecidableEq α] (w : Weights α) (ps : List α) : Weights α :=
  ps.foldr pivot (initial w)

theorem initial_correct [DecidableEq α] (w : Weights α) (a b : α) (d : ℤ) :
    AtMost (initial w a b) d ↔ Lower w [] a b d := by
  rw [initial,atMost_least]
  constructor
  · intro h
    rcases h with ⟨t,h,l⟩ | ⟨t,h,l⟩
    · split at h
      · obtain rfl := Option.some.inj h
        subst b
        exact ⟨0,.empty a,l⟩
      · contradiction
    · exact ⟨t,.edge h,l⟩
  · rintro ⟨t,p,l⟩
    cases p with
    | empty => exact .inl ⟨0,by simp,l⟩
    | edge h => exact .inr ⟨_,h,l⟩
    | comp h => simp at h

theorem recurrence_correct [DecidableEq α] (w : Weights α) (nonneg : NoNegativeClosed w)
    (ps : List α) (a b : α) (d : ℤ) :
    AtMost (recurrence w ps a b) d ↔ Lower w ps a b d := by
  induction ps generalizing a b d with
  | nil => exact initial_correct w a b d
  | cons k ks ih =>
    simp only [recurrence,List.foldr_cons,pivot,atMost_least,atMost_plus]
    change (AtMost (recurrence w ks a b) d ∨ ∃ x y,
      AtMost (recurrence w ks a k) x ∧ AtMost (recurrence w ks k b) y ∧ x+y ≤ d) ↔ _
    simp only [ih,lower_pivot ks k a b d (fun c p => nonneg k c p.walk)]

abbrev Matrix (n : ℕ) := Vector (Vector (Option ℤ) n) n

def view (d : Matrix n) : Weights (Fin n) := fun i j => (d.get i).get j

def tabulate (w : Weights (Fin n)) : Matrix n :=
  Vector.ofFn fun i => Vector.ofFn (w i)

@[simp] theorem view_tabulate (w : Weights (Fin n)) (i j : Fin n) :
    view (tabulate w) i j = w i j := by simp [view,tabulate,Vector.get]

def indexedPivot (k : Fin n) (d : Matrix n) : Matrix n := tabulate (pivot k (view d))

def indexed (w : Weights (Fin n)) (ps : List (Fin n)) : Matrix n :=
  ps.foldr indexedPivot (tabulate (initial w))

theorem indexed_agrees (w : Weights (Fin n)) (ps : List (Fin n)) (a b : Fin n) :
    view (indexed w ps) a b = recurrence w ps a b := by
  induction ps generalizing a b with
  | nil => simp [indexed,recurrence]
  | cons k ks ih =>
    simp only [indexed,List.foldr_cons,indexedPivot,view_tabulate,pivot,recurrence]
    change least (view (indexed w ks) a b)
      (plus (view (indexed w ks) a k) (view (indexed w ks) k b)) =
      least (recurrence w ks a b) (plus (recurrence w ks a k) (recurrence w ks k b))
    rw [ih,ih,ih]

/-- Reverse the index list for the chapter's increasing pivot order. -/
def run (w : Weights (Fin n)) : Matrix n := indexed w (List.finRange n).reverse

theorem run_correct (w : Weights (Fin n)) (nonneg : NoNegativeClosed w) (a b : Fin n) (d : ℤ) :
    AtMost (view (run w) a b) d ↔ ∃ x, Walk w a b x ∧ x ≤ d := by
  rw [run,indexed_agrees,recurrence_correct w nonneg]
  constructor
  · rintro ⟨x,p,le⟩
    exact ⟨x,p.walk,le⟩
  · rintro ⟨x,p,le⟩
    exact ⟨x,p.admissible.mono (fun k _ => by simp),le⟩

theorem run_some (w : Weights (Fin n)) (nonneg : NoNegativeClosed w) (a b : Fin n) (d : ℤ)
    (h : view (run w) a b = some d) : Walk w a b d ∧ ∀ x, Walk w a b x → d ≤ x := by
  have least (x : ℤ) (p : Walk w a b x) : d ≤ x := by
    have e := (run_correct w nonneg a b x).mpr ⟨x,p,le_rfl⟩
    simpa [h,AtMost] using e
  obtain ⟨x,p,le⟩ := (run_correct w nonneg a b d).mp (by simp [h,AtMost])
  have eq := le_antisymm le (least x p)
  exact ⟨eq ▸ p,least⟩

/-- One complete vertex-square sweep per pivot, plus the initial matrix. -/
def cellWrites (n pivots : ℕ) := (pivots+1)*n*n

theorem writes_run (n : ℕ) : cellWrites n (List.finRange n).reverse.length = n^3+n^2 := by
  simp [cellWrites,Nat.add_mul,Nat.pow_succ,Nat.add_comm]

end CLRS.AllPairs.Floyd
