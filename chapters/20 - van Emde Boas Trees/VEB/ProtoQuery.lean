import VEB.ProtoDelete

namespace CLRS.VEB.Proto

def preferred (largest : Bool) (x y : Fin n) : Prop :=
  if largest then y ≤ x else x ≤ y

@[simp] theorem preferred_refl (largest : Bool) (x : Fin n) : preferred largest x x := by
  cases largest <;> simp [preferred]

theorem combine_le (i j k l : Fin (width h)) (a : i ≤ k) (b : i = k → j ≤ l) :
    combine i j ≤ combine k l := by
  by_cases e : i = k
  · have g := b e
    subst k
    exact Nat.add_le_add_left g _
  · have o : i.val + 1 ≤ k.val := (Nat.lt_of_le_of_ne a (fun eq => e (Fin.ext eq)))
    have m := Nat.mul_le_mul_right (width h) o
    rw [Nat.add_mul,Nat.one_mul] at m
    have low := j.isLt
    change i.val * width h + j.val ≤ k.val * width h + l.val
    omega

theorem combine_preferred (d : Bool) (i j k l : Fin (width h))
    (p : preferred d i k) (q : i = k → preferred d j l) :
    preferred d (combine i j) (combine k l) := by
  cases d
  · exact combine_le i j k l p q
  · exact combine_le k l i j p (fun e => q e.symm)

/-- Follow the extremal occupied cluster in the summary, then the
extremal slot in that cluster. -/
def extreme (largest : Bool) : {h : ℕ} → Tree h → Option (Fin (width h))
  | 0, (a,b) =>
    if largest then
      if b then some ⟨1, by decide⟩ else if a then some ⟨0, by decide⟩ else none
    else
      if a then some ⟨0, by decide⟩ else if b then some ⟨1, by decide⟩ else none
  | _+1, (s,cs) =>
    (extreme largest s).bind fun i => (extreme largest (cs i)).map (combine i)

def minimum := @extreme false
def maximum := @extreme true

def ExtremeSpec (d : Bool) (p : Tree h) : Option (Fin (width h)) → Prop
  | none => ∀ x, member p x = false
  | some x => member p x = true ∧ ∀ y, member p y = true → preferred d x y

theorem extreme_spec (d : Bool) (p : Tree h) (v : Valid p) :
    ExtremeSpec d p (extreme d p) := by
  induction h with
  | zero =>
    cases p with
    | mk a b =>
      cases d <;> cases a <;> cases b <;>
        simp [ExtremeSpec,extreme,member,preferred] <;>
        (intro ⟨y,hy⟩; change y < 2 at hy;
         have yy : y = 0 ∨ y = 1 := by omega;
         rcases yy with rfl | rfl <;> decide +revert)
  | succ h ih =>
    cases p with
    | mk s cs =>
      obtain ⟨sv,cv,ss⟩ := v
      have es := ih s sv
      cases a : extreme d s with
      | none =>
        rw [a] at es
        simp only [extreme,a,Option.none_bind,ExtremeSpec]
        intro x
        have ex := es (hi x)
        cases eb : member (cs (hi x)) (lo x)
        · exact eb
        · have e := (ss (hi x)).mpr ⟨_,eb⟩
          simp [e] at ex
      | some i =>
        rw [a] at es
        have ec := ih (cs i) (cv i)
        cases b : extreme d (cs i) with
        | none =>
          rw [b] at ec
          obtain ⟨j,hj⟩ := (ss i).mp es.1
          have e := ec j
          simp [hj] at e
        | some j =>
          rw [b] at ec
          simp only [extreme,a,Option.some_bind,b,Option.map_some,ExtremeSpec]
          refine ⟨?_, ?_⟩
          · simpa [member] using ec.1
          · intro x ex
            have ei := es.2 (hi x) ((ss (hi x)).mpr ⟨lo x,ex⟩)
            have ej : i = hi x → preferred d j (lo x) := by
              intro e
              exact ec.2 _ (by simpa only [e] using ex)
            simpa only [combine_parts] using combine_preferred d i j (hi x) (lo x) ei ej

theorem minimum_none_empty (p : Tree h) (v : Valid p) (e : minimum p = none) :
    ∀ x, member p x = false := by
  have h := extreme_spec false p v
  change extreme false p = none at e
  simpa only [e,ExtremeSpec] using h

end CLRS.VEB.Proto
