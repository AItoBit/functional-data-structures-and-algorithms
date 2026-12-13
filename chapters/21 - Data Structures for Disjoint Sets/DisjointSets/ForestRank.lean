import DisjointSets.ForestExercises
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

namespace CLRS.DisjointSets.Forest

noncomputable def component (s : State n) (r : Fin n) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun x => Reach s.parent x r

@[simp] theorem mem_component {s : State n} {r x : Fin n} :
    x ∈ component s r ↔ Reach s.parent x r := by
  classical
  simp [component]

def RankMass (s : State n) : Prop :=
  ∀ r, s.parent r = r → 2 ^ s.rank r ≤ (component s r).card

theorem make_mass (n : ℕ) : RankMass (make n) := by
  intro r _
  have hr : r ∈ component (make n) r := mem_component.mpr ⟨[], .root rfl⟩
  have pos := Finset.card_pos.mpr ⟨r, hr⟩
  exact pos

theorem component_disjoint {s : State n} {a b : Fin n} (ne : a ≠ b) :
    Disjoint (component s a) (component s b) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨xs,wa⟩ := mem_component.mp hx
  obtain ⟨ys,wb⟩ := mem_component.mp hy
  exact ne (wa.unique wb)

theorem linkTo_mass {s : State n} {a b : Fin n} {bump : Bool} (hs : RankMass s)
    (ne : a ≠ b) (ha : s.parent a = a) (hb : s.parent b = b)
    (eq : bump = true → s.rank a = s.rank b) :
    RankMass (linkTo s a b bump) := by
  classical
  intro r hr
  have na : r ≠ a := by
    intro e
    subst r
    simp [linkTo,Ne.symm ne] at hr
  have oldRoot : s.parent r = r := by simpa [linkTo,na] using hr
  have split : component s a ∪ component s b ⊆ component (linkTo s a b bump) b := by
    intro x h
    rcases Finset.mem_union.mp h with h | h
    · have h' := linkTo_reach (bump:=bump) ne ha hb (mem_component.mp h)
      exact mem_component.mpr (by simpa [redirect] using h')
    · have h' := linkTo_reach (bump:=bump) ne ha hb (mem_component.mp h)
      exact mem_component.mpr (by simpa [redirect,Ne.symm ne] using h')
  have sub : component s r ⊆ component (linkTo s a b bump) r := by
    intro x h
    have q := linkTo_reach (bump:=bump) ne ha hb (mem_component.mp h)
    exact mem_component.mpr (by simpa [redirect,na] using q)
  have oldBound := hs r oldRoot
  by_cases rb : r = b
  · subst r
    cases bump with
    | false =>
      simpa [linkTo] using oldBound.trans (Finset.card_le_card sub)
    | true =>
      have oldA := hs a ha
      rw [eq rfl] at oldA
      have total := Finset.card_le_card split
      rw [Finset.card_union_of_disjoint (component_disjoint ne)] at total
      have r : (linkTo s a b true).rank b = s.rank b + 1 := by simp [linkTo]
      rw [r,Nat.pow_succ]
      omega
  · simpa [linkTo,rb] using oldBound.trans (Finset.card_le_card sub)

theorem link_mass {s : State n} {a b : Fin n} (hs : RankMass s)
    (ha : s.parent a = a) (hb : s.parent b = b) : RankMass (s.link a b) := by
  by_cases e : a = b
  · simpa [State.link,e] using hs
  · by_cases order : s.rank b < s.rank a
    · simpa [State.link,e,order] using
        (linkTo_mass (bump := false) hs (Ne.symm e) hb ha (by simp))
    · rw [State.link,if_neg e, if_neg order]
      exact linkTo_mass hs e ha hb (fun h => beq_iff_eq.mp h)

theorem find_mass {s s' : State n} {x r : Fin n} {c : ℕ}
    (hs : s.Valid) (mass : RankMass s) (h : s.find x = some (s',r,c)) :
    RankMass s' := by
  obtain ⟨_,_,_,rk,path⟩ := find_spec hs h
  intro q hq
  have same : component s' q = component s q := by
    ext x'
    simpa only [mem_component] using path x' q
  rw [same,rk]
  obtain ⟨_,w⟩ := (path q q).mp ⟨[],.root hq⟩
  exact mass q w.root_eq

theorem union_mass {s u : State n} {x y : Fin n} {cost : ℕ}
    (hs : s.Valid) (mass : RankMass s) (h : s.union x y = some (u,cost)) : RankMass u := by
  cases e : s.find x with
  | none => simp [State.union,e,Option.bind] at h
  | some out =>
    obtain ⟨s₁,a,c₁⟩ := out
    cases f : s₁.find y with
    | none => simp [State.union,e,f,Option.bind] at h
    | some out =>
      obtain ⟨s₂,b,c₂⟩ := out
      simp [State.union,e,f,Option.bind] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨v₁,w₁,_,_,rel₁⟩ := find_spec hs e
      obtain ⟨_,w₂,_,_,rel₂⟩ := find_spec v₁ f
      obtain ⟨_,wa⟩ := (rel₂ x a).mpr ((rel₁ x a).mpr w₁)
      obtain ⟨_,wb⟩ := (rel₂ y b).mpr w₂
      exact link_mass (find_mass v₁ (find_mass hs mass e) f) wa.root_eq wb.root_eq

theorem root_rank_log {s : State n} (hs : RankMass s) {r : Fin n} (hr : s.parent r = r) :
    s.rank r ≤ Nat.log 2 n := by
  have le : 2 ^ s.rank r ≤ n :=
    (hs r hr).trans (by exact card_finset_fin_le (component s r))
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) le

theorem find_log {s s' : State n} {x r : Fin n} {c : ℕ}
    (hs : s.Valid) (mass : RankMass s) (h : s.find x = some (s',r,c)) :
    c ≤ Nat.log 2 n + 1 := by
  obtain ⟨_,⟨_,w⟩,_,_,_⟩ := find_spec hs h
  have a := find_cost_rank hs h
  have b := root_rank_log mass w.root_eq
  omega

end CLRS.DisjointSets.Forest
