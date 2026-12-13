import ShortestPaths.BellmanCycles

namespace CLRS.ShortestPaths.Properties

open Bellman

def Shortest (es : List (Arc n)) (s v : Fin n) (c : ℤ) : Prop :=
  (∃ k, Walk es s v c k) ∧ ∀ z k, Walk es s v z k → c ≤ z

def Unreachable (es : List (Arc n)) (s v : Fin n) : Prop :=
  ∀ c k, ¬ Walk es s v c k

def Unbounded (es : List (Arc n)) (s v : Fin n) : Prop :=
  ∀ b : ℤ, ∃ c < b, ∃ k, Walk es s v c k

theorem finite_unique {es : List (Arc n)} {s v : Fin n} {a b : ℤ}
    (h : Shortest es s v a) (g : Shortest es s v b) : a = b := by
  obtain ⟨i,p⟩ := h.1
  obtain ⟨j,q⟩ := g.1
  exact le_antisymm (h.2 _ _ q) (g.2 _ _ p)

theorem triangle {es : List (Arc n)} {s : Fin n} {a b : ℤ} {e : Arc n}
    (edge : e ∈ es) (hu : Shortest es s e.src a) (hv : Shortest es s e.dst b) :
    b ≤ a + e.weight := by
  obtain ⟨k,path⟩ := hu.1
  exact hv.2 _ _ (.step edge path)

/-- A finite estimate always comes from a real graph walk; in particular
an unreachable vertex keeps its infinite estimate under every scan. -/
theorem unreachable_invariant {es xs : List (Arc n)} {s v : Fin n}
    (members : ∀ a ∈ xs, a ∈ es) (hv : Unreachable es s v) :
    pass xs (initial s) v = none := by
  have invariant := fold_sound members (init_sound es s)
  cases eq : pass xs (initial s) v with
  | none => rfl
  | some c =>
    obtain ⟨k,p⟩ := invariant v c eq
    exact (hv c k p).elim

theorem optimal_subpath {es : List (Arc n)} {s u v t : Fin n} {a b c : ℤ} {i j k : ℕ}
    (before : Walk es s u a i) (middle : Walk es u v b j) (after : Walk es v t c k)
    (best : Shortest es s t (a+b+c)) : Shortest es u v b := by
  refine ⟨⟨j,middle⟩,?_⟩
  intro z len replacement
  have shorter := (before.append replacement).append after
  have h := best.2 _ _ shorter
  omega

theorem negative_cycle_unbounded {es : List (Arc n)} {s u v : Fin n}
    {a b c : ℤ} {i j k : ℕ}
    (before : Walk es s u a i) (cycle : Walk es u u b j)
    (negative : b < 0) (after : Walk es u v c k) : Unbounded es s v := by
  have repeated (r : ℕ) : Walk es s u (a+(r:ℤ)*b) (i+r*j) := by
    induction r with
    | zero => simpa using before
    | succ r ih =>
      have e := ih.append cycle
      simpa [Nat.succ_mul,Int.natCast_succ,Int.add_mul,Int.add_assoc,Nat.add_assoc] using e
  intro limit
  let r := (a+c-limit+1).toNat
  have enough : a+c-limit+1 ≤ (r:ℤ) := by
    omega
  have small := Int.mul_le_mul_of_nonneg_left (show b ≤ -1 by omega)
    (show (0:ℤ) ≤ r by omega)
  refine ⟨a+(r:ℤ)*b+c,by omega,_,(repeated r).append after⟩

structure Tracked (n : ℕ) where
  dist : Labels n
  parent : Fin n → Option (Fin n)

def start (s : Fin n) : Tracked n := ⟨initial s,fun _ => none⟩

def trackedRelax (d : Tracked n) (e : Arc n) : Tracked n :=
  ⟨relax d.dist e,fun v =>
    if v = e.dst ∧ improves d.dist e then some e.src else d.parent v⟩

def trackedPass (s : Fin n) (xs : List (Arc n)) : Tracked n :=
  xs.foldl trackedRelax (start s)

theorem source_update_negative {es : List (Arc n)} {s : Fin n} {d : Tracked n}
    {e : Arc n} (em : e ∈ es) (ht : e.dst = s)
    (sound : Sound es s d.dist) (bound : Upper (d.dist s) 0)
    (improve : improves d.dist e = true) :
    ∃ c k, c < 0 ∧ Walk es s s c k := by
  obtain ⟨old,od,oldLe⟩ := bound
  have newUpper := relax_upper d.dist e s 0 ⟨old,od,oldLe⟩
  obtain ⟨new,nd,newLe⟩ := newUpper
  have neq : new ≠ old := by
    intro eq
    have ne := of_decide_eq_true improve
    have contra : relax d.dist e e.dst = d.dist e.dst := by
      rw [ht,nd,od,eq]
    exact ne contra
  have newOld : new ≤ old := by
    have h := relax_upper d.dist e s old ⟨old,od,le_rfl⟩
    simpa [nd] using h
  obtain ⟨len,walk⟩ := relax_sound sound em s new nd
  exact ⟨new,len,by omega,walk⟩

/-- At initialization all estimates are infinite except the source, so no
nonempty predecessor path is needed. A strict write to the source implies
a negative closed walk reachable at the source. -/
theorem source_parent_negative (es xs : List (Arc n)) (s : Fin n)
    (sub : ∀ e ∈ xs, e ∈ es)
    (event : (trackedPass s xs).parent s ≠ none) :
    ∃ c k, c < 0 ∧ Walk es s s c k := by
  have go (esToScan : List (Arc n)) (d : Tracked n)
      (hs : Sound es s d.dist) (bound : Upper (d.dist s) 0)
      (hp : d.parent s = none)
      (sub : ∀ e ∈ esToScan, e ∈ es)
      (event : (esToScan.foldl trackedRelax d).parent s ≠ none) :
      ∃ c k, c < 0 ∧ Walk es s s c k := by
    induction esToScan generalizing d with
    | nil => exact (event hp).elim
    | cons e tail ih =>
      have em := sub e (by simp)
      by_cases good : s = e.dst ∧ improves d.dist e = true
      · exact source_update_negative em good.1.symm hs bound good.2
      · exact ih (trackedRelax d e) (relax_sound hs em) (relax_upper _ _ _ _ bound)
          (by simp [trackedRelax,good,hp]) (fun a h => sub a (by simp [h])) event
  exact go xs (start s) (init_sound es s) (by simp [start,initial]) rfl sub event

end CLRS.ShortestPaths.Properties
