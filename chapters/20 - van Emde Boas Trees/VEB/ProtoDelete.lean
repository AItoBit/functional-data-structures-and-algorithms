import VEB.Proto
import Mathlib.Data.List.FinRange

namespace CLRS.VEB.Proto

/-- Scan only the actual leaves. Summary entries are skipped throughout
the scan, so each bit is inspected at most once. -/
def inhabitedKeys : {h : ℕ} → Tree h → Bool
  | 0, (a,b) => a || b
  | h+1, (_,cs) => (List.finRange (width h)).any fun i => inhabitedKeys (cs i)

theorem inhabitedKeys_spec (p : Tree h) :
    inhabitedKeys p = true ↔ ∃ x, member p x = true := by
  induction h with
  | zero =>
    rcases p with ⟨a,b⟩
    change (a || b) = true ↔ _
    constructor
    · intro e
      rcases (by simpa using e : a = true ∨ b = true) with ha | hb
      · exact ⟨⟨0,by decide⟩,ha⟩
      · exact ⟨⟨1,by decide⟩,hb⟩
    · rintro ⟨x,hx⟩
      unfold member at hx
      split at hx
      · simp [hx]
      · simp [hx]
  | succ h ih =>
    rcases p with ⟨s,cs⟩
    simp only [inhabitedKeys,List.any_eq_true,List.mem_finRange,true_and,ih]
    constructor
    · rintro ⟨i,j,e⟩
      exact ⟨combine i j, by simpa [member] using e⟩
    · rintro ⟨x,e⟩
      exact ⟨hi x,lo x,e⟩

/-- Recompute the changed cluster's summary bit by scanning its keys. -/
def erase : {h : ℕ} → Tree h → Fin (width h) → Tree h
  | 0, (a,b), x => if x.val = 0 then (false,b) else (a,false)
  | _+1, (s,cs), x =>
    let i := hi x
    let child := erase (cs i) (lo x)
    let sum := if inhabitedKeys child then s else erase s i
    (sum, fun j => if j = i then child else cs j)

theorem member_erase (p : Tree h) (x y : Fin (width h)) :
    member (erase p x) y = true ↔ y ≠ x ∧ member p y = true := by
  induction h with
  | zero =>
    cases p with
    | mk a b =>
      cases x with
      | mk x hx =>
        cases y with
        | mk y hy =>
          change x < 2 at hx
          change y < 2 at hy
          have xx : x = 0 ∨ x = 1 := by omega
          have yy : y = 0 ∨ y = 1 := by omega
          rcases xx with rfl | rfl <;> rcases yy with rfl | rfl <;>
            simp [member,erase,Fin.mk.injEq]
  | succ h ih =>
    cases p with
    | mk s cs =>
      by_cases e : hi y = hi x
      · have xy : lo y = lo x ↔ y = x := by
          refine ⟨fun l => ?_, fun h => congrArg lo h⟩
          simpa using congrArg₂ combine e l
        simp only [erase,member,if_pos e,ih,not_congr xy]
        rw [e]
      · have ne : y ≠ x := fun eq => e (congrArg hi eq)
        simp [erase,member,if_neg e,ne]

theorem erase_valid (p : Tree h) (x : Fin (width h)) (v : Valid p) :
    Valid (erase p x) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    cases p with
    | mk s cs =>
      obtain ⟨sv,cv,ss⟩ := v
      let i := hi x
      let c := erase (cs i) (lo x)
      change Valid (if inhabitedKeys c then s else erase s i) ∧
        (∀ j, Valid (if j = i then c else cs j)) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · split
        · exact sv
        · exact ih _ _ sv
      · intro j
        split
        · exact ih _ _ (cv _)
        · exact cv _
      · intro j
        change member (if inhabitedKeys c then s else erase s i) j = true ↔
          ∃ k, member (if j = i then c else cs j) k = true
        by_cases nj : j = i
        · subst j
          rw [if_pos rfl]
          by_cases cn : inhabitedKeys c = true
          · rw [if_pos cn]
            have ex := (inhabitedKeys_spec c).mp cn
            refine ⟨fun _ => ex, fun _ => (ss i).mpr ?_⟩
            obtain ⟨k, hk⟩ := ex
            exact ⟨k, ((member_erase _ _ _).mp hk).2⟩
          · rw [if_neg cn, member_erase]
            simp [← inhabitedKeys_spec,cn]
        · rw [if_neg nj]
          split
          · exact ss j
          · simp [member_erase,nj,ss j]

end CLRS.VEB.Proto
