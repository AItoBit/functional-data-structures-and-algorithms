import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange

namespace CLRS.AllPairs.Closure

abbrev Relation (α : Type) := α → α → Bool

inductive Reach (g : Relation α) : α → α → Prop
  | refl (a : α) : Reach g a a
  | arc : g a b = true → Reach g a b
  | trans : Reach g a b → Reach g b c → Reach g a c

inductive Via (g : Relation α) (ks : List α) : α → α → Prop
  | refl (a : α) : Via g ks a a
  | arc : g a b = true → Via g ks a b
  | trans : m ∈ ks → Via g ks a m → Via g ks m b → Via g ks a b

theorem Via.mono {g : Relation α} {ps qs : List α} {a b : α}
    (p : Via g ps a b) (h : ∀ i ∈ ps, i ∈ qs) : Via g qs a b := by
  induction p with
  | refl a => exact .refl a
  | arc e => exact .arc e
  | trans m _ _ ia ib => exact .trans (h _ m) ia ib

theorem Via.reach {g : Relation α} {ps : List α} {a b : α}
    (p : Via g ps a b) : Reach g a b := by
  induction p with
  | refl a => exact .refl a
  | arc e => exact .arc e
  | trans _ _ _ ia ib => exact .trans ia ib

theorem Reach.via {g : Relation (Fin n)} {a b : Fin n} (p : Reach g a b) :
    Via g (List.finRange n) a b := by
  induction p with
  | refl a => exact .refl a
  | arc e => exact .arc e
  | trans _ _ ia ib => exact .trans (List.mem_finRange _) ia ib

theorem via_nil {g : Relation α} {a b : α} :
    Via g [] a b ↔ a=b ∨ g a b = true := by
  constructor
  · intro p
    cases p with
    | refl => exact .inl rfl
    | arc e => exact .inr e
    | trans m => simp at m
  · rintro (rfl | e)
    · exact .refl _
    · exact .arc e

theorem via_cons {g : Relation α} {ps : List α} {k a b : α} :
    Via g (k::ps) a b ↔ Via g ps a b ∨ (Via g ps a k ∧ Via g ps k b) := by
  constructor
  · intro p
    induction p with
    | refl a => exact .inl (.refl a)
    | arc e => exact .inl (.arc e)
    | trans m _ _ ia ib =>
      rcases List.mem_cons.mp m with rfl | old
      · exact .inr ⟨ia.elim id And.left,ib.elim id And.right⟩
      · rcases ia with s | ⟨s,t⟩ <;> rcases ib with u | ⟨u,v⟩
        · exact .inl (.trans old s u)
        · exact .inr ⟨.trans old s u,v⟩
        · exact .inr ⟨s,.trans old t u⟩
        · exact .inr ⟨s,v⟩
  · have emb {a b} (p : Via g ps a b) : Via g (k::ps) a b :=
      p.mono (fun _ h => List.mem_cons_of_mem _ h)
    rintro (p | ⟨p,q⟩)
    · exact emb p
    · exact .trans List.mem_cons_self (emb p) (emb q)

def prime [DecidableEq α] (g : Relation α) : Relation α := fun a b => decide (a=b) || g a b

def pivot (k : α) (t : Relation α) : Relation α := fun a b => t a b || (t a k && t k b)

def recurrence [DecidableEq α] (g : Relation α) (ps : List α) : Relation α :=
  ps.foldr pivot (prime g)

theorem recurrence_correct [DecidableEq α] (g : Relation α) (ks : List α) (a b : α) :
    recurrence g ks a b = true ↔ Via g ks a b := by
  induction ks generalizing a b with
  | nil => simp [recurrence,prime,via_nil]
  | cons k ks ih =>
    change pivot k (recurrence g ks) a b = true ↔ _
    simp [pivot,via_cons,ih]

abbrev Matrix (n : ℕ) := Vector (Vector Bool n) n

def view (d : Matrix n) : Relation (Fin n) := fun i j => (d.get i).get j

def tabulate (w : Relation (Fin n)) : Matrix n := Vector.ofFn fun i => Vector.ofFn (w i)

@[simp] theorem view_tabulate (w : Relation (Fin n)) (i j : Fin n) :
    view (tabulate w) i j = w i j := by simp [view,tabulate,Vector.get]

def indexedPivot (k : Fin n) (d : Matrix n) : Matrix n := tabulate (pivot k (view d))

def indexed (w : Relation (Fin n)) (ps : List (Fin n)) : Matrix n :=
  ps.foldr indexedPivot (tabulate (prime w))

theorem indexed_agrees (w : Relation (Fin n)) (ps : List (Fin n)) (a b : Fin n) :
    view (indexed w ps) a b = recurrence w ps a b := by
  induction ps generalizing a b with
  | nil => simp [indexed,recurrence]
  | cons k ks ih =>
    change view (indexedPivot k (indexed w ks)) a b = pivot k (recurrence w ks) a b
    simp [indexedPivot,pivot,ih]

def run (w : Relation (Fin n)) : Matrix n := indexed w (List.finRange n).reverse

theorem run_correct (w : Relation (Fin n)) (a b : Fin n) :
    view (run w) a b = true ↔ Reach w a b := by
  rw [run,indexed_agrees,recurrence_correct]
  exact ⟨Via.reach, fun h => h.via.mono (by intro; simp)⟩

end CLRS.AllPairs.Closure
