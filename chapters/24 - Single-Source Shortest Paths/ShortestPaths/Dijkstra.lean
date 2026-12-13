import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

namespace CLRS.ShortestPaths.Dijkstra

abbrev Adj (n : ℕ) := Fin n → List (Fin n × ℤ)
abbrev Distance (n : ℕ) := Fin n → WithTop ℤ

/-- A directed walk from the chosen source. The constructor appends an edge. -/
inductive Walk (g : Adj n) (source : Fin n) : Fin n → ℤ → Prop
  | start : Walk g source source 0
  | step {u v : Fin n} {c w : ℤ} :
      Walk g source u c → (v,w) ∈ g u → Walk g source v (c+w)

def Sound (g : Adj n) (s : Fin n) (d : Distance n) : Prop :=
  ∀ (v : Fin n) (c : ℤ), d v = (c : WithTop ℤ) → Walk g s v c

def Lower (g : Adj n) (s : Fin n) (d : Distance n) (v : Fin n) : Prop :=
  ∀ c, Walk g s v c → d v ≤ (c : WithTop ℤ)

def Nonnegative (g : Adj n) : Prop :=
  ∀ u v w, (v,w) ∈ g u → 0 ≤ w

def initDist (s : Fin n) : Distance n :=
  fun x => if x = s then 0 else ⊤

def relax (d : Distance n) (a : WithTop ℤ) (e : Fin n × ℤ) : Distance n :=
  fun v => if v = e.1 then min (d v) (a + (e.2 : WithTop ℤ)) else d v

def relaxRow (g : Adj n) (d : Distance n) (u : Fin n) : Distance n :=
  (g u).foldl (fun ds e => relax ds (d u) e) d

/-- Linear scan of the queue, preserving the first candidate on ties. -/
def pop (d : Distance n) : List (Fin n) → Option (Fin n × List (Fin n))
  | [] => none
  | x :: xs =>
    match pop d xs with
    | none => some (x, [])
    | some (u,us) =>
      if d x ≤ d u then some (x,xs) else some (u,x::us)

theorem pop_none (d : Distance n) (xs : List (Fin n)) :
    pop d xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [pop]
  | cons x xs =>
    cases e : pop d xs with
    | none => simp [pop,e]
    | some p =>
      obtain ⟨u,us⟩ := p
      by_cases le : d x ≤ d u <;> simp [pop,e,le]

theorem pop_spec (d : Distance n) (xs : List (Fin n)) (u : Fin n) (us : List (Fin n))
    (h : pop d xs = some (u,us)) :
    xs.Perm (u::us) ∧ ∀ v ∈ xs, d u ≤ d v := by
  induction xs generalizing u us with
  | nil => simp [pop] at h
  | cons x xs ih =>
    cases e : pop d xs with
    | none =>
      obtain rfl := (pop_none d xs).mp e
      simp only [pop,e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp
    | some p =>
      obtain ⟨y,ys⟩ := p
      have ⟨eq,least⟩ := ih y ys e
      by_cases le : d x ≤ d y
      · simp only [pop,e,if_pos le,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨.refl _, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact le_rfl
        · exact le.trans (least v hv)
      · simp only [pop,e,if_neg le,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨(eq.cons _).trans (.swap _ _ _), ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact le_of_not_ge le
        · exact least v hv

def run (g : Adj n) : ℕ → List (Fin n) → Distance n → Distance n
  | 0, _, d => d
  | k+1, q, d =>
    match pop d q with
    | none => d
    | some (u,remaining) => run g k remaining (relaxRow g d u)

def dijkstra (g : Adj n) (s : Fin n) : Distance n :=
  run g n (List.finRange n) (initDist s)

theorem sound_initialize (g : Adj n) (s : Fin n) : Sound g s (initDist s) := by
  intro v c h
  by_cases e : v = s
  · subst v
    have hc : c = 0 := by
      exact WithTop.coe_inj.mp (by simpa [initDist] using h.symm)
    subst c
    exact .start
  · simp [initDist,e] at h

theorem finite_add {a : WithTop ℤ} {w c : ℤ}
    (h : a + (w : WithTop ℤ) = (c : WithTop ℤ)) :
    ∃ k : ℤ, a = (k : WithTop ℤ) ∧ c = k+w := by
  cases a using WithTop.recTopCoe with
  | top => simp at h
  | coe k =>
    have e : k+w=c := WithTop.coe_inj.mp (by simpa only [WithTop.coe_add] using h)
    exact ⟨k,rfl,e.symm⟩

theorem sound_relax {g : Adj n} {s u : Fin n} {a : WithTop ℤ}
    (edges : ∀ k : ℤ, a = (k : WithTop ℤ) → Walk g s u k) {e : Fin n × ℤ} (he : e ∈ g u)
    {d : Distance n} (sd : Sound g s d) : Sound g s (relax d a e) := by
  intro v c eq
  by_cases h : v=e.1
  · subst v
    rw [relax,if_pos rfl] at eq
    rcases min_choice (d e.1) (a + (e.2 : WithTop ℤ)) with h | h
    · exact sd _ c (h.symm.trans eq)
    · obtain ⟨k,hk,rfl⟩ := finite_add (h.symm.trans eq)
      exact .step (edges k hk) he
  · exact sd _ c (by simpa [relax,h] using eq)

theorem sound_fold {g : Adj n} {s u : Fin n} {a : WithTop ℤ}
    (src : ∀ k : ℤ, a = (k : WithTop ℤ) → Walk g s u k)
    (es : List (Fin n × ℤ)) (esub : ∀ e ∈ es, e ∈ g u)
    (d : Distance n) (sd : Sound g s d) :
    Sound g s (es.foldl (fun ds e => relax ds a e) d) := by
  induction es generalizing d with
  | nil => exact sd
  | cons e es ih =>
    exact ih (fun x hx => esub x (by simp [hx])) _ (sound_relax src (esub e (by simp)) sd)

theorem sound_row {g : Adj n} {s u : Fin n} {d : Distance n}
    (sd : Sound g s d) : Sound g s (relaxRow g d u) :=
  sound_fold (sd u) (g u) (fun _ h => h) d sd

theorem relax_le (d : Distance n) (a : WithTop ℤ) (e : Fin n × ℤ) (v : Fin n) :
    relax d a e v ≤ d v := by
  unfold relax
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem fold_le (es : List (Fin n × ℤ)) (a : WithTop ℤ) (d : Distance n) (v : Fin n) :
    es.foldl (fun ds e => relax ds a e) d v ≤ d v := by
  induction es generalizing d with
  | nil => exact le_rfl
  | cons e es ih => exact (ih (relax d a e)).trans (relax_le d a e v)

theorem row_le (g : Adj n) (d : Distance n) (u v : Fin n) :
    relaxRow g d u v ≤ d v := fold_le _ _ _ _

theorem relaxes_fold (es : List (Fin n × ℤ)) (a : WithTop ℤ) (d : Distance n)
    (v : Fin n) (w : ℤ) (h : (v,w) ∈ es) :
    es.foldl (fun ds e => relax ds a e) d v ≤ a + (w : WithTop ℤ) := by
  induction es generalizing d with
  | nil => simp at h
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (fold_le es a _ v).trans (by simp [relax])
    · exact ih _ h

theorem stable_lower {g : Adj n} {s v : Fin n} {d d' : Distance n}
    (sd' : Sound g s d') (lo : Lower g s d v) (hd : d' v ≤ d v) :
    d' v = d v := by
  apply le_antisymm hd
  cases e : d' v using WithTop.recTopCoe with
  | top => exact le_top
  | coe c => exact lo c (sd' v c e)

structure Invariant (g : Adj n) (s : Fin n) (q : List (Fin n)) (d : Distance n) : Prop where
  sound : Sound g s d
  source : d s ≤ 0
  settled : ∀ v ∉ q, Lower g s d v
  boundary : ∀ u ∉ q, ∀ v ∈ q, ∀ w, (v,w) ∈ g u → d v ≤ d u + (w : WithTop ℤ)

/-- The first unextracted vertex on any walk to a queued vertex already
has a sufficiently low key. This proves the selected minimum is final. -/
theorem frontier {g : Adj n} {s : Fin n} {d : Distance n} {q : List (Fin n)}
    (inv : Invariant g s q d)
    (weights : ∀ x ∈ q, ∀ y w, (y,w) ∈ g x → 0 ≤ w)
    {u : Fin n} (smallest : ∀ v ∈ q, d u ≤ d v)
    {v : Fin n} {c : ℤ} (path : Walk g s v c) (queued : v ∈ q) :
    d u ≤ (c : WithTop ℤ) := by
  induction path with
  | start => exact (smallest _ queued).trans inv.source
  | @step x y l w _ he ih =>
    by_cases qx : x ∈ q
    · have nonneg := weights x qx y w he
      have hw : (l : WithTop ℤ) ≤ ((l+w : ℤ) : WithTop ℤ) := by
        exact_mod_cast (by omega : l ≤ l+w)
      exact (ih qx).trans hw
    · have h := (smallest y queued).trans (inv.boundary x qx y queued w he)
      have lo := inv.settled x qx l ‹Walk g s x l›
      exact h.trans (by rw [WithTop.coe_add]; exact add_le_add_right lo _)

theorem invariant_update {g : Adj n} {s : Fin n} {q rest : List (Fin n)} {d : Distance n}
    (inv : Invariant g s q d)
    {u : Fin n} (pick : pop d q = some (u,rest)) (low : Lower g s d u) :
    Invariant g s rest (relaxRow g d u) := by
  have p := (pop_spec d q u rest pick).1
  have que (v : Fin n) : v ∈ q ↔ v = u ∨ v ∈ rest := p.mem_iff.trans List.mem_cons
  have sd := sound_row (u:=u) inv.sound
  refine ⟨sd, (row_le g d u s).trans inv.source, ?_, ?_⟩
  · intro v hv c path
    have old : d v ≤ (c : WithTop ℤ) := by
      by_cases e : v=u
      · subst v; exact low c path
      · exact inv.settled v (fun h => hv (((que _).mp h).resolve_left e)) c path
    exact (row_le g d u v).trans old
  · intro x xout v vin w edge
    by_cases xeq : x=u
    · subst x
      rw [stable_lower sd low (row_le g d u u)]
      exact relaxes_fold _ _ _ _ _ edge
    · have xo : x ∉ q := fun h => xout (((que _).mp h).resolve_left xeq)
      rw [stable_lower sd (inv.settled x xo) (row_le g d u x)]
      exact (row_le g d u v).trans (inv.boundary x xo v ((que _).mpr (.inr vin)) w edge)

theorem invariant_step {g : Adj n} {s : Fin n} {q rest : List (Fin n)} {d : Distance n}
    (inv : Invariant g s q d)
    (weights : ∀ x ∈ q, ∀ y w, (y,w) ∈ g x → 0 ≤ w)
    {u : Fin n} (pick : pop d q = some (u,rest)) :
    Invariant g s rest (relaxRow g d u) := by
  obtain ⟨p,smallest⟩ := pop_spec d q u rest pick
  have us := p.mem_iff.mpr (List.mem_cons_self (a := u))
  exact invariant_update inv pick (fun _ path => frontier inv weights smallest path us)

theorem initial_invariant (g : Adj n) (s : Fin n) : Invariant g s (List.finRange n) (initDist s) where
  sound := sound_initialize g s
  source := by simp [initDist]
  settled := by intro v nv; exact (nv (List.mem_finRange v)).elim
  boundary := by intro v nv; exact (nv (List.mem_finRange v)).elim

theorem run_correct_local {g : Adj n} {s : Fin n}
    (k : ℕ) (q : List (Fin n)) (d : Distance n) (inv : Invariant g s q d)
    (len : q.length ≤ k) (weights : ∀ x ∈ q, ∀ y w, (y,w) ∈ g x → 0 ≤ w) :
    Sound g s (run g k q d) ∧ ∀ v, Lower g s (run g k q d) v := by
  induction k generalizing q d with
  | zero =>
    have e : q = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst q
    exact ⟨inv.sound,fun v => inv.settled v (by simp)⟩
  | succ k ih =>
    cases e : pop d q with
    | none =>
      have q0 := (pop_none d q).mp e
      simp only [run,e]
      exact ⟨inv.sound,fun v => inv.settled v (by simp [q0])⟩
    | some p =>
      obtain ⟨u,us⟩ := p
      have hp := (pop_spec d q u us e).1.length_eq
      simp only [List.length_cons] at hp
      simpa only [run,e] using ih us _ (invariant_step inv weights e) (by omega)
        (fun x hx y w hw => weights x ((pop_spec d q u us e).1.mem_iff.mpr
          (List.mem_cons_of_mem _ hx)) y w hw)

theorem run_correct {g : Adj n} {s : Fin n} (weights : Nonnegative g)
    (k : ℕ) (q : List (Fin n)) (d : Distance n) (inv : Invariant g s q d)
    (len : q.length ≤ k) :
    Sound g s (run g k q d) ∧ ∀ v, Lower g s (run g k q d) v :=
  run_correct_local k q d inv len (fun x _ => weights x)

theorem dijkstra_correct (g : Adj n) (s : Fin n) (weights : Nonnegative g) :
    Sound g s (dijkstra g s) ∧ ∀ v, Lower g s (dijkstra g s) v :=
  run_correct weights n _ _ (initial_invariant g s) (by simp)

theorem dijkstra_infinite_iff (g : Adj n) (s v : Fin n) (weights : Nonnegative g) :
    dijkstra g s v = ⊤ ↔ ¬ ∃ c, Walk g s v c := by
  constructor
  · rintro e ⟨c,h⟩
    have b := (dijkstra_correct g s weights).2 v c h
    simp [e] at b
  · intro missing
    cases e : dijkstra g s v using WithTop.recTopCoe with
    | top => rfl
    | coe c => exact (missing ⟨c,(dijkstra_correct g s weights).1 v c e⟩).elim

end CLRS.ShortestPaths.Dijkstra
