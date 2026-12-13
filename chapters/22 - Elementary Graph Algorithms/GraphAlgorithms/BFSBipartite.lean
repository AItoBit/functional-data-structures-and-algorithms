import GraphAlgorithms.BFS
import Mathlib.Data.List.FinRange

namespace CLRS.GraphAlgorithms.BFS

def Proper (g : Adj n) (color : Fin n → Bool) : Prop :=
  ∀ u v, Edge g u v → color u ≠ color v

def reachableBit (g : Adj n) (v r : Fin n) : Bool := (distance g r v).isSome

def rootOf (g : Adj n) (v : Fin n) : Fin n :=
  ((List.finRange n).find? (reachableBit g v)).getD v

theorem root_reaches (g : Adj n) (v : Fin n) :
    ∃ k, distance g (rootOf g v) v = some k := by
  have hs : distance g v v = some 0 :=
    (distance_iff g v v 0).mpr ⟨.start,fun k h => (Nat.not_lt_zero k h).elim⟩
  cases h : (List.finRange n).find? (reachableBit g v) with
  | none => exact ⟨0,by simp [rootOf,h,hs]⟩
  | some r =>
    have sr := List.find?_some h
    cases e : distance g r v with
    | none => simp [reachableBit,e] at sr
    | some k => exact ⟨k,by simp [rootOf,h,e]⟩

theorem reachableBit_edge (g : Adj n) (u v r : Fin n)
    (a : Edge g u v) (b : Edge g v u) :
    reachableBit g u r = reachableBit g v r := by
  unfold reachableBit
  cases h : distance g r u with
  | none =>
    cases h' : distance g r v with
    | none => rfl
    | some k =>
      obtain ⟨j,_,hj⟩ := distance_complete g r u (k+1) ((distance_sound g r v k h').1.step b)
      rw [h] at hj
      contradiction
  | some k =>
    obtain ⟨j,_,hj⟩ := distance_complete g r v (k+1) ((distance_sound g r u k h).1.step a)
    simp [hj]

theorem sameRoot (g : Adj n) (u v : Fin n) (a : Edge g u v) (b : Edge g v u) :
    rootOf g u = rootOf g v := by
  have h : reachableBit g u = reachableBit g v := funext (fun r => reachableBit_edge g u v r a b)
  unfold rootOf
  rw [h]
  cases e : (List.finRange n).find? (reachableBit g v) with
  | some r => rfl
  | none =>
    have hs : distance g v v = some 0 :=
      (distance_iff g v v 0).mpr ⟨.start,fun k q => (Nat.not_lt_zero k q).elim⟩
    exact ((List.find?_eq_none.mp e) v (List.mem_finRange v) (by simp [reachableBit,hs])).elim

def componentParity (g : Adj n) (v : Fin n) : Bool :=
  ((distance g (rootOf g v) v).getD 0 % 2 == 0)

theorem walk_alternates (g : Adj n) (f : Fin n → Bool) (proper : Proper g f)
    {s v : Fin n} {d : ℕ} (h : Walk g s v d) :
    f v = if d % 2 = 0 then f s else !(f s) := by
  induction h with
  | start => rfl
  | @step u v k path edge ih =>
    have he := proper u v edge
    have comp : f v = !(f u) := by
      cases hu : f u <;> cases hv : f v <;> simp_all
    rw [comp,ih]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h,h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h,h']

theorem componentParity_proper (g : Adj n)
    (sym : ∀ u v, Edge g u v → Edge g v u) {f : Fin n → Bool} (proper : Proper g f) :
    Proper g (componentParity g) := by
  intro u v edge e
  have same := sameRoot g u v edge (sym _ _ edge)
  obtain ⟨du,eu⟩ := root_reaches g u
  obtain ⟨dv,ev⟩ := root_reaches g v
  have pu := walk_alternates g f proper (distance_sound g (rootOf g u) u du eu).1
  have pv := walk_alternates g f proper (distance_sound g (rootOf g v) v dv ev).1
  have mod : (du % 2 = 0) ↔ (dv % 2 = 0) := by
    simpa [componentParity,eu,ev] using e
  have both : f u = f v := by
    rw [pu,pv,same]
    by_cases h : du % 2 = 0
    · simp [h,mod.mp h]
    · have h' : dv % 2 ≠ 0 := fun p => h (mod.mpr p)
      simp [h,h']
  exact proper _ _ edge both

def checkColor (g : Adj n) (color : Fin n → Bool) : Bool :=
  (List.finRange n).all fun u => (g u).all fun v => color u != color v

theorem checkColor_iff (g : Adj n) (color : Fin n → Bool) :
    checkColor g color = true ↔ Proper g color := by
  simp [checkColor,Proper,Edge]

/-- A reference two-color algorithm: choose the first reachable root
and color by parity of the breadth-first distance from that root. -/
def bipartite (g : Adj n) : Option (Fin n → Bool) :=
  if checkColor g (componentParity g) then some (componentParity g) else none

theorem bipartite_sound (g : Adj n) (f : Fin n → Bool)
    (e : bipartite g = some f) : Proper g f := by
  unfold bipartite at e
  split at e
  · have eq := Option.some.inj e
    subst f
    exact (checkColor_iff g _).mp ‹_›
  · contradiction

theorem bipartite_complete (g : Adj n) (sym : ∀ u v, Edge g u v → Edge g v u)
    (existsColor : ∃ f, Proper g f) : ∃ f, bipartite g = some f := by
  obtain ⟨f,h⟩ := existsColor
  exact ⟨componentParity g,by simp [bipartite,(checkColor_iff _ _).mpr
    (componentParity_proper g sym h)]⟩

end CLRS.GraphAlgorithms.BFS
