import ShortestPaths.Bellman
import Mathlib.Data.Fintype.Card

namespace CLRS.ShortestPaths.Bellman

theorem Walk.append {es : List (Arc n)} {s t u : Fin n} {a b : ℤ} {i j : ℕ}
    (l : Walk es s t a i) (r : Walk es t u b j) :
    Walk es s u (a+b) (i+j) := by
  induction r with
  | zero => simpa using l
  | step mem w ih => simpa [Int.add_assoc,Nat.add_assoc] using Walk.step mem ih

/-- All closed walks reachable from the source have nonnegative weight. -/
def NoNegative (es : List (Arc n)) (s : Fin n) : Prop :=
  ∀ v, (∃ c k, Walk es s v c k) → ∀ c k, Walk es v v c k → 0 ≤ c

theorem success_noNegative (es : List (Arc n)) (s : Fin n)
    (ok : (run es s).2 = true) : NoNegative es s := by
  rintro v ⟨c,k,p⟩ w j cycle
  obtain ⟨a,exactD,le⟩ := stable_bound (check_stable es (labels es s (n-1)) ok)
    (source_upper es s (n-1)) p
  have ha : (run es s).1 v = some a := exactD
  obtain ⟨⟨d,q⟩,minimal⟩ := (success_exact es s v ok).1 a ha
  have e := minimal (a+w) (d+j) (q.append cycle)
  omega

/-- A forward-oriented presentation records all vertices, including both
endpoints, to make cycle excision explicit. -/
inductive Trail (es : List (Arc n)) : Fin n → Fin n → List (Fin n) → ℤ → Prop
  | zero (x : Fin n) : Trail es x x [x] 0
  | step {e : Arc n} {y : Fin n} {vs : List (Fin n)} {c : ℤ} :
      e ∈ es → Trail es e.dst y vs c → Trail es e.src y (e.src::vs) (e.weight+c)

theorem Trail.length_pos {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) : 0 < vs.length := by cases t <;> simp

theorem Trail.walk {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) : Walk es x y c (vs.length-1) := by
  induction t with
  | zero => exact .zero
  | @step e y vs c mem tail ih =>
    have first : Walk es e.src e.dst e.weight 1 := by
      simpa using Walk.step mem (Walk.zero (es:=es) (s:=e.src))
    have len : 1 + (vs.length-1) = (e.src::vs).length-1 := by
      have := tail.length_pos
      simp
      omega
    simpa only [len] using first.append ih

theorem Trail.snoc {es : List (Arc n)} {x y : Fin n} {e : Arc n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) (mem : e ∈ es) (hy : y = e.src) :
    Trail es x e.dst (vs++[e.dst]) (c+e.weight) := by
  induction t with
  | zero x =>
    subst x
    simpa using Trail.step mem (Trail.zero (es:=es) e.dst)
  | step m tail ih =>
    simpa [Int.add_assoc,Nat.add_assoc] using Trail.step m (ih hy)

theorem Walk.trail {es : List (Arc n)} {s v : Fin n} {c : ℤ} {k : ℕ}
    (w : Walk es s v c k) : ∃ vs, Trail es s v vs c := by
  induction w with
  | zero => exact ⟨_,.zero _⟩
  | step mem _ ih => obtain ⟨vs,t⟩ := ih; exact ⟨_,t.snoc mem rfl⟩

/-- Cut a trail at an occurrence of a vertex, retaining the suffix. -/
theorem Trail.split {es : List (Arc n)} {x y z : Fin n} {vs : List (Fin n)} {c : ℤ}
    (t : Trail es x y vs c) (h : z ∈ vs) :
    ∃ pre suffix a b, vs = pre ++ suffix ∧ c = a+b ∧
      Trail es x z (pre++[z]) a ∧ Trail es z y suffix b := by
  induction t with
  | zero x =>
    have zx := List.mem_singleton.mp h
    subst z
    exact ⟨[],[x],0,0,rfl,rfl,.zero _, .zero _⟩
  | @step e y vs c mem tail ih =>
    rcases List.mem_cons.mp h with eq | hz
    · subst z
      exact ⟨[],_,0,e.weight+c,rfl,by simp,.zero _,.step mem tail⟩
    · obtain ⟨pre,suf,a,b,ids,cost,left,right⟩ := ih hz
      exact ⟨e.src::pre,suf,e.weight+a,b,by simp [ids],by omega,.step mem left,right⟩

/-- Excise closed subwalks without increasing cost. -/
theorem Trail.shorten {es : List (Arc n)} {s x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (h : NoNegative es s) (t : Trail es x y vs c) (reach : ∃ a k, Walk es s x a k) :
    ∃ zs d, Trail es x y zs d ∧ zs.Nodup ∧ d ≤ c := by
  induction t with
  | zero x => exact ⟨[x],0,.zero _,by simp,le_rfl⟩
  | @step e y vs c mem tail ih =>
    have reachesDst : ∃ a k, Walk es s e.dst a k := by
      obtain ⟨a,k,w⟩ := reach
      exact ⟨a+e.weight,k+1,.step mem w⟩
    obtain ⟨zs,d,q,nd,dc⟩ := ih reachesDst
    by_cases inZ : e.src ∈ zs
    · obtain ⟨pre,suf,a,b,ids,cost,left,right⟩ := q.split inZ
      have cyc := (Trail.step mem left).walk
      have nonnegative := h e.src reach _ _ cyc
      rw [ids] at nd
      exact ⟨suf,b,right,(List.nodup_append.mp nd).2.1,by omega⟩
    · exact ⟨e.src::zs,e.weight+d,.step mem q,List.nodup_cons.mpr ⟨inZ,nd⟩,by omega⟩

theorem simple_bound {n : ℕ} (vs : List (Fin n)) (nd : vs.Nodup) :
    vs.length ≤ n := by
  have e : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup nd
  rw [← e]
  simpa using Finset.card_le_card (Finset.subset_univ vs.toFinset)

theorem noNegative_lower (es : List (Arc n)) (s v : Fin n) (h : NoNegative es s)
    {c : ℤ} {k : ℕ} (walk : Walk es s v c k) :
    Upper (labels es s (n-1) v) c := by
  obtain ⟨vs,t⟩ := walk.trail
  obtain ⟨zs,d,q,nd,dc⟩ := t.shorten h ⟨0,0,.zero⟩
  have small := simple_bound zs nd
  obtain ⟨x,xe,xd⟩ := bounded_walk_upper q.walk (n-1) (by omega)
  exact ⟨x,xe,xd.trans dc⟩

theorem noNegative_success (es : List (Arc n)) (s : Fin n) (h : NoNegative es s) :
    (run es s).2 = true := by
  let d := labels es s (n-1)
  have st : Stable es d := by
    intro e mem a hu
    obtain ⟨b,eq,le⟩ := hu
    obtain ⟨k,p⟩ := labels_sound es s (n-1) e.src _ eq
    obtain ⟨c,ec,lc⟩ := noNegative_lower es s _ h (Walk.step mem p)
    exact ⟨c,ec,by omega⟩
  have notImprove : ∀ e ∈ es, improves d e = false := by
    intro e mem
    unfold improves
    rw [relax,if_pos rfl]
    cases z : d e.src with
    | none => cases d e.dst <;> simp [extend,z,best]
    | some a =>
      obtain ⟨b,eq,le⟩ := st e mem a (by simp [z])
      simp [extend,z,eq,best,min_eq_left le]
  change (!(es.any (improves d))) = true
  by_cases bad : es.any (improves d) = true
  · obtain ⟨e,em,b⟩ := List.any_eq_true.mp bad
    rw [notImprove e em] at b
    contradiction
  · simp [Bool.eq_false_iff.mpr bad]

theorem success_iff (es : List (Arc n)) (s : Fin n) :
    (run es s).2 = true ↔ NoNegative es s :=
  ⟨success_noNegative es s,noNegative_success es s⟩

theorem failure_iff (es : List (Arc n)) (s : Fin n) :
    (run es s).2 = false ↔
      ∃ v, (∃ c k, Walk es s v c k) ∧ ∃ c k, Walk es v v c k ∧ c < 0 := by
  classical
  rw [Bool.eq_false_iff]
  change ¬ ((run es s).2 = true) ↔ _
  rw [success_iff]
  unfold NoNegative
  push_neg
  rfl

end CLRS.ShortestPaths.Bellman
