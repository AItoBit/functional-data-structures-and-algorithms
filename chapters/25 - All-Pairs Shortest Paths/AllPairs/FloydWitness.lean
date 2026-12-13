import AllPairs.Floyd

namespace CLRS.AllPairs.Floyd

/-- A reconstruction tree. Its interior nodes record the split vertex for
the winning stage; leaves are edges or empty diagonal walks. -/
inductive Trace (α : Type)
  | empty (a : α)
  | arc (a b : α) (cost : ℤ)
  | split (k : α) (left right : Trace α)
  deriving Repr

def Trace.arcs : Trace α → List (α × α × ℤ)
  | .empty _ => []
  | .arc a b d => [(a,b,d)]
  | .split _ l r => l.arcs ++ r.arcs

def Trace.predecessor (p : Trace α) : Option α := p.arcs.getLast?.map Prod.fst

inductive ArcList (w : Weights α) : α → α → ℤ → List (α × α × ℤ) → Prop
  | empty (a : α) : ArcList w a a 0 []
  | arc : w a b = some d → ArcList w a b d [(a,b,d)]
  | comp : ArcList w a k x l → ArcList w k b y r → ArcList w a b (x+y) (l++r)

inductive Cert (w : Weights α) (ps : List α) : α → α → ℤ → Trace α → Prop
  | empty (a : α) : Cert w ps a a 0 (.empty a)
  | arc : w a b = some d → Cert w ps a b d (.arc a b d)
  | split : k ∈ ps → Cert w ps a k x l → Cert w ps k b y r →
      Cert w ps a b (x+y) (.split k l r)

theorem Cert.arcs {w : Weights α} {ps : List α} {a b d p}
    (h : Cert w ps a b d p) : ArcList w a b d p.arcs := by
  induction h with
  | empty a => exact .empty a
  | arc e => exact .arc e
  | split _ _ _ l r => exact .comp l r

theorem Cert.via {w : Weights α} {ps : List α} {a b d p}
    (h : Cert w ps a b d p) : Via w ps a b d := by
  induction h with
  | empty a => exact .empty a
  | arc e => exact .edge e
  | split k _ _ l r => exact .comp k l r

theorem Cert.mono {w : Weights α} {ps qs : List α} {a b d p}
    (h : Cert w ps a b d p) (sub : ∀ k ∈ ps, k ∈ qs) : Cert w qs a b d p := by
  induction h with
  | empty a => exact .empty a
  | arc e => exact .arc e
  | split k _ _ l r => exact .split (sub _ k) l r

abbrev Choice (α : Type) := Option (ℤ × Trace α)

def keep (p q : Choice α) : Choice α :=
  match p, q with
  | none, q => q
  | p, none => p
  | some (a,p), some (b,q) => if a ≤ b then some (a,p) else some (b,q)

theorem keep_either (a b : Choice α) : keep a b = a ∨ keep a b = b := by
  cases a with
  | none => cases b <;> exact .inr rfl
  | some a =>
    cases b with
    | none => exact .inl rfl
    | some b =>
      rcases a with ⟨x,p⟩
      rcases b with ⟨y,q⟩
      by_cases h : x ≤ y
      · exact .inl (by simp [keep,h])
      · exact .inr (by simp [keep,h])

theorem keep_distance (a b : Choice α) :
    (keep a b).map Prod.fst = least (a.map Prod.fst) (b.map Prod.fst) := by
  cases a with
  | none => cases b <;> rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      rcases a with ⟨x,p⟩
      rcases b with ⟨y,q⟩
      by_cases h : x ≤ y
      · simp [keep,least,h,min_eq_left]
      · simp [keep,least,h,min_eq_right (by omega : y ≤ x)]

def stitch (k : α) (a b : Choice α) : Choice α :=
  match a, b with
  | some (x,p), some (y,q) => some (x+y, .split k p q)
  | _, _ => none

def traceInitial [DecidableEq α] (w : Weights α) (a b : α) : Choice α :=
  keep (if a=b then some (0,.empty a) else none) ((w a b).map fun d => (d,.arc a b d))

def tracePivot (k : α) (t : α → α → Choice α) (a b : α) : Choice α :=
  keep (t a b) (stitch k (t a k) (t k b))

def traceRecurrence [DecidableEq α] (w : Weights α) (ps : List α) : α → α → Choice α :=
  ps.foldr tracePivot (traceInitial w)

theorem stitch_distance (k : α) (a b : Choice α) :
    (stitch k a b).map Prod.fst = plus (a.map Prod.fst) (b.map Prod.fst) := by
  cases a with
  | none => cases b <;> rfl
  | some a =>
    cases b with
    | none => rfl
    | some b => rcases a with ⟨_,_⟩; rcases b with ⟨_,_⟩; rfl

theorem trace_distance [DecidableEq α] (w : Weights α) (ps : List α) (a b : α) :
    (traceRecurrence w ps a b).map Prod.fst = recurrence w ps a b := by
  induction ps generalizing a b with
  | nil =>
    change (traceInitial w a b).map Prod.fst = initial w a b
    rw [traceInitial,keep_distance,initial]
    cases h : w a b <;> by_cases e : a=b <;> simp [h,e]
  | cons k ks ih =>
    change (keep (traceRecurrence w ks a b)
      (stitch k (traceRecurrence w ks a k) (traceRecurrence w ks k b))).map Prod.fst = _
    rw [keep_distance,stitch_distance,ih,ih,ih]
    rfl

theorem trace_certified [DecidableEq α] (w : Weights α) (ps : List α) (a b : α)
    (x : ℤ) (p : Trace α) (h : traceRecurrence w ps a b = some (x,p)) :
    Cert w ps a b x p := by
  induction ps generalizing a b x p with
  | nil =>
    change traceInitial w a b = _ at h
    let l : Choice α := if a=b then some (0,.empty a) else none
    let r : Choice α := (w a b).map fun d => (d,.arc a b d)
    change keep l r = _ at h
    rcases keep_either l r with sel | sel
    · rw [sel] at h
      by_cases e : a=b
      · subst b
        have eq : (0,Trace.empty a) = (x,p) := by simpa [l] using h
        have hx := congrArg Prod.fst eq
        have hp := congrArg Prod.snd eq
        simp at hx hp
        subst x
        subst p
        exact .empty a
      · simp [l,e] at h
    · rw [sel] at h
      cases hd : w a b with
      | none => simp [r,hd] at h
      | some v =>
        have eq : (v,Trace.arc a b v) = (x,p) := by simpa [r,hd] using h
        have hx := congrArg Prod.fst eq
        have hp := congrArg Prod.snd eq
        simp at hx hp
        subst x
        subst p
        exact .arc hd
  | cons k ks ih =>
    let l := traceRecurrence w ks a b
    let r := stitch k (traceRecurrence w ks a k) (traceRecurrence w ks k b)
    change keep l r = _ at h
    have emb {a b x p} (h : Cert w ks a b x p) : Cert w (k::ks) a b x p :=
      h.mono (fun _ hm => List.mem_cons_of_mem _ hm)
    rcases keep_either l r with sel | sel
    · rw [sel] at h
      exact emb (ih _ _ _ _ h)
    · rw [sel] at h
      cases hl : traceRecurrence w ks a k with
      | none => simp [r,hl,stitch] at h
      | some a' =>
        cases hr : traceRecurrence w ks k b with
        | none =>
          rcases a' with ⟨_,_⟩
          simp [r,hl,hr,stitch] at h
        | some b' =>
          rcases a' with ⟨y,l'⟩
          rcases b' with ⟨z,r'⟩
          simp only [r,hl,hr,stitch,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .split List.mem_cons_self (emb (ih _ _ _ _ hl)) (emb (ih _ _ _ _ hr))

abbrev TraceMatrix (n : ℕ) := Vector (Vector (Choice (Fin n)) n) n

def viewTrace (d : TraceMatrix n) (i j : Fin n) : Choice (Fin n) := (d.get i).get j

def tabulateTrace (w : Fin n → Fin n → Choice (Fin n)) : TraceMatrix n :=
  Vector.ofFn fun i => Vector.ofFn (w i)

@[simp] theorem view_trace_tabulate (w : Fin n → Fin n → Choice (Fin n)) (i j : Fin n) :
    viewTrace (tabulateTrace w) i j = w i j := by simp [viewTrace,tabulateTrace,Vector.get]

def indexedTrace (w : Weights (Fin n)) (ps : List (Fin n)) : TraceMatrix n :=
  ps.foldr (fun k a => tabulateTrace (tracePivot k (viewTrace a))) (tabulateTrace (traceInitial w))

theorem indexed_trace_agrees (w : Weights (Fin n)) (ps : List (Fin n)) (a b : Fin n) :
    viewTrace (indexedTrace w ps) a b = traceRecurrence w ps a b := by
  induction ps generalizing a b with
  | nil => simp [indexedTrace,traceRecurrence]
  | cons k ks ih =>
    change viewTrace (tabulateTrace (tracePivot k (viewTrace (indexedTrace w ks)))) a b =
      tracePivot k (traceRecurrence w ks) a b
    simp [tracePivot,ih]

theorem reconstructed_shortest (w : Weights (Fin n)) (ok : NoNegativeClosed w)
    (a b : Fin n) (d : ℤ) (p : Trace (Fin n))
    (h : viewTrace (indexedTrace w (List.finRange n).reverse) a b = some (d,p)) :
    ArcList w a b d p.arcs ∧ ∀ x, Walk w a b x → d ≤ x := by
  rw [indexed_trace_agrees] at h
  have c := trace_certified w _ a b d p h
  have val := trace_distance w (List.finRange n).reverse a b
  rw [h] at val
  have r : view (run w) a b = some d := by
    rw [run,indexed_agrees]
    exact val.symm
  exact ⟨c.arcs,(run_some w ok a b d r).2⟩

/-- A target-diagonal tie can erase an existing predecessor when the
right-hand predecessor is selected on equality. -/
def tieCounterexample : Option (Fin 2) :=
  let w : Weights (Fin 2) := fun a b => if a=0 ∧ b=1 then some 1 else none
  let d := initial w
  let p (a b : Fin 2) := if a=b then none else (w a b).map fun _ => a
  if d 0 1 = plus (d 0 1) (d 1 1) then p 1 1 else p 0 1

theorem tie_loses_predecessor : tieCounterexample = none := by decide

end CLRS.AllPairs.Floyd
