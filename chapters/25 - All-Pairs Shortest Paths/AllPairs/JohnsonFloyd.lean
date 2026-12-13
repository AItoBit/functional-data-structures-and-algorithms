import AllPairs.JohnsonIndexed
import AllPairs.FloydCycles

namespace CLRS.AllPairs.Johnson
open CLRS.ShortestPaths

def foldWeight : List ℤ → Option ℤ
  | [] => none
  | x :: xs => Bellman.best (some x) (foldWeight xs)

theorem foldWeight_attained (xs : List ℤ) (c : ℤ)
    (h : foldWeight xs = some c) : c ∈ xs := by
  induction xs with
  | nil => simp [foldWeight] at h
  | cons d ds ih =>
    rcases Bellman.best_value h with e|e
    · simp [Option.some.inj e]
    · exact List.mem_cons_of_mem _ (ih e)

theorem foldWeight_le (xs : List ℤ) (c : ℤ) (h : c ∈ xs) :
    Bellman.Upper (foldWeight xs) c := by
  induction xs with
  | nil => simp at h
  | cons d ds ih =>
    change Bellman.Upper (Bellman.best (some d) (foldWeight ds)) c
    rw [Bellman.upper_best,Bellman.upper_some]
    rcases List.mem_cons.mp h with rfl|e
    · exact Or.inl le_rfl
    · exact Or.inr (ih e)

def arcWeights (es : List (Arc n)) (u v : Fin n) : List ℤ :=
  (es.filter fun e => e.src == u && e.dst == v).map Bellman.Arc.weight

theorem arcWeights_iff (es : List (Arc n)) (u v : Fin n) (c : ℤ) :
    c ∈ arcWeights es u v ↔ edgeList es u v c := by
  simp [arcWeights,edgeList,and_assoc]

/-- Minimize over parallel arcs before forming the matrix representation. -/
def edgeMatrix (es : List (Arc n)) : Floyd.Weights (Fin n) :=
  fun u v => foldWeight (arcWeights es u v)

theorem fly_back {es : List (Arc n)} {s t : Fin n} {d : ℤ}
    (p : Floyd.Walk (edgeMatrix es) s t d) : ∃ k, Bellman.Walk es s t d k := by
  induction p with
  | empty => exact ⟨0,.zero⟩
  | edge h =>
    obtain ⟨a,ma,rfl,rfl,rfl⟩ := (arcWeights_iff _ _ _ _).1 (foldWeight_attained _ _ h)
    exact ⟨1,by simpa using Bellman.Walk.step ma (Bellman.Walk.zero (es := es) (s := a.src))⟩
  | comp p q ih₁ ih₂ =>
    obtain ⟨i,p⟩ := ih₁
    obtain ⟨j,q⟩ := ih₂
    exact ⟨i+j,p.append q⟩

theorem fly_forward {es : List (Arc n)} {s t : Fin n} {d : ℤ} {k : ℕ}
    (p : Bellman.Walk es s t d k) :
    ∃ c, Floyd.Walk (edgeMatrix es) s t c ∧ c ≤ d := by
  induction p with
  | zero => exact ⟨0,.empty _,le_rfl⟩
  | @step e c n mem prev ih =>
    obtain ⟨x,hx,lx⟩ := ih
    obtain ⟨a,ae,ale⟩ := foldWeight_le (arcWeights es e.src e.dst) e.weight
      ((arcWeights_iff _ _ _ _).2 ⟨e,mem,rfl,rfl,rfl⟩)
    exact ⟨x+a,.comp hx (.edge ae),add_le_add lx ale⟩

theorem negative_matrix_iff (es : List (Arc n)) :
    Floyd.negativeDiagonal (Floyd.run (edgeMatrix es)) = true ↔ Negative es := by
  rw [Floyd.negative_cycle_iff]
  constructor
  · intro ⟨a,d,p,nd⟩
    obtain ⟨k,w⟩ := fly_back p
    exact ⟨a,d,k,w,nd⟩
  · intro ⟨a,d,k,p,nd⟩
    obtain ⟨c,w,le⟩ := fly_forward p
    exact ⟨a,c,w,le.trans_lt nd⟩

theorem vectorRun_floyd (es : List (Arc n)) (d : MatrixVector n) (ok : vectorRun es = some d) :
    ∀ u v, (d.get u).get v = Floyd.view (Floyd.run (edgeMatrix es)) u v := by
  have nneg : Floyd.NoNegativeClosed (edgeMatrix es) := by
    intro u c p
    by_contra! h
    obtain ⟨k,t⟩ := fly_back p
    have q := (vectorRun_failure es).2 ⟨u,c,k,t,h⟩
    simp [ok] at q
  intro u v
  have spec := vectorRun_correct es d ok u v
  cases h : (d.get u).get v with
  | none =>
    rw [h] at spec
    cases t : Floyd.view (Floyd.run (edgeMatrix es)) u v with
    | none => rfl
    | some a =>
      obtain ⟨k,p⟩ := fly_back (Floyd.run_some _ nneg _ _ _ t).1
      exact (spec ⟨a,k,(bellman_walk_iff es _ _ _ _).1 p⟩).elim
  | some a =>
    rw [h] at spec
    obtain ⟨k,att⟩ := spec.1
    obtain ⟨c,p,ca⟩ := fly_forward ((bellman_walk_iff es _ _ _ _).2 att)
    obtain ⟨b,t,ba⟩ := (Floyd.run_correct _ nneg u v a).2 ⟨c,p,ca⟩
    obtain ⟨k',p'⟩ := fly_back (Floyd.run_some _ nneg _ _ _ t).1
    have ab := spec.2 _ _ ((bellman_walk_iff es _ _ _ _).1 p')
    rw [t,le_antisymm ab ba]

end CLRS.AllPairs.Johnson
