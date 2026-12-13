import VEB.ProtoQuery

namespace CLRS.VEB.Proto

def after (back : Bool) (x y : Fin n) : Prop :=
  if back then y < x else x < y

instance (back : Bool) (x y : Fin n) : Decidable (after back x y) :=
  by unfold after; split <;> infer_instance

theorem combine_lt_iff (i j k l : Fin (width h)) :
    combine i j < combine k l ↔ i < k ∨ i = k ∧ j < l := by
  constructor
  · intro a
    by_cases c : i < k
    · exact .inl c
    · by_cases eq : i = k
      · subst k
        exact .inr ⟨rfl, Nat.lt_of_add_lt_add_left a⟩
      · exfalso
        change ¬i.val < k.val at c
        have g : k.val < i.val := Nat.lt_of_le_of_ne (by omega) (fun e => eq (Fin.ext e.symm))
        have no := combine_le k l i j (Nat.le_of_lt g)
          (fun e => False.elim (eq e.symm))
        exact Nat.not_lt_of_ge no a
  · rintro (c | ⟨eq,a⟩)
    · have step : i.val + 1 ≤ k.val := c
      have m := Nat.mul_le_mul_right (width h) step
      rw [Nat.add_mul,Nat.one_mul] at m
      have lt := j.isLt
      change i.val * width h + j.val < k.val * width h + l.val
      omega
    · subst k
      exact Nat.add_lt_add_left a _

theorem after_parts (d : Bool) (x y : Fin (width (h+1))) :
    after d x y ↔ after d (hi x) (hi y) ∨ hi x = hi y ∧ after d (lo x) (lo y) := by
  have cmp := combine_lt_iff (hi x) (lo x) (hi y) (lo y)
  have rev := combine_lt_iff (hi y) (lo y) (hi x) (lo x)
  simp only [combine_parts] at cmp rev
  cases d
  · exact cmp
  · simpa only [after,if_true,eq_comm] using rev

theorem preferred_of_after {d : Bool} {x y : Fin n} (a : after d x y) :
    preferred d x y := by
  cases d <;> exact Nat.le_of_lt a

theorem ne_of_after {d : Bool} {x y : Fin n} (a : after d x y) : x ≠ y := by
  rintro rfl
  cases d <;> exact Nat.lt_irrefl _ a

/-- Look first in the current cluster. On exhaustion use a successor
or predecessor of its index, then the suitable extremum in that cluster. -/
def neighbor (back : Bool) : {h : ℕ} → Tree h → Fin (width h) → Option (Fin (width h))
  | 0, (a,b), x =>
    if back then
      if x.val = 1 ∧ a then some ⟨0, by decide⟩ else none
    else
      if x.val = 0 ∧ b then some ⟨1, by decide⟩ else none
  | _+1, (s,cs), x =>
    match neighbor back (cs (hi x)) (lo x) with
    | some j => some (combine (hi x) j)
    | none => (neighbor back s (hi x)).bind fun i => (extreme back (cs i)).map (combine i)

def successor := @neighbor false
def predecessor := @neighbor true

def NeighborSpec (d : Bool) (p : Tree h) (x : Fin (width h)) : Option (Fin (width h)) → Prop
  | none => ∀ y, member p y = true → ¬after d x y
  | some z => member p z = true ∧ after d x z ∧
      ∀ y, member p y = true → after d x y → preferred d z y

theorem neighbor_spec (d : Bool) (p : Tree h) (x : Fin (width h)) (v : Valid p) :
    NeighborSpec d p x (neighbor d p x) := by
  induction h with
  | zero =>
    cases x with
    | mk x hx =>
      change x < 2 at hx
      have xx : x = 0 ∨ x = 1 := by omega
      cases p with
      | mk a b =>
        rcases xx with rfl | rfl <;> cases d <;> cases a <;> cases b <;>
          simp [NeighborSpec,neighbor,member,after,preferred] <;>
          (intro ⟨y,hy⟩; change y < 2 at hy;
           have yy : y = 0 ∨ y = 1 := by omega;
           rcases yy with rfl | rfl <;> decide +revert)
  | succ h ih =>
    cases p with
    | mk s cs =>
      obtain ⟨sv,cv,ss⟩ := v
      have ch := ih (cs (hi x)) (lo x) (cv _)
      cases ec : neighbor d (cs (hi x)) (lo x) with
      | some j =>
        rw [ec] at ch
        rw [neighbor,ec]
        refine ⟨by simpa [member] using ch.1, ?_, ?_⟩
        · exact (after_parts _ _ _).mpr (.inr (by simpa using ch.2.1))
        · intro y ym later
          rcases (after_parts _ _ _).mp later with c | ⟨e,l⟩
          · have pr := combine_preferred d (hi x) j (hi y) (lo y)
                (preferred_of_after c) (fun eq => (ne_of_after c eq).elim)
            simpa using pr
          · have pr := combine_preferred d (hi x) j (hi y) (lo y)
                (e ▸ preferred_refl d (hi x))
                (fun _ => ch.2.2 _ (by simpa only [e] using ym) l)
            simpa using pr
      | none =>
        rw [ec] at ch
        have sh := ih s (hi x) sv
        have laterCluster : ∀ y, member (h:=h+1) (s,cs) y = true →
            after d x y → after d (hi x) (hi y) := by
          intro y ym later
          rcases (after_parts _ _ _).mp later with c | ⟨e,l⟩
          · exact c
          · exact (ch _ (by simpa only [member,e] using ym) l).elim
        rw [neighbor,ec]
        cases es : neighbor d s (hi x) with
        | none =>
          rw [es] at sh
          simp only [Option.none_bind,NeighborSpec]
          intro y ym later
          exact sh _ ((ss (hi y)).mpr ⟨lo y,ym⟩) (laterCluster y ym later)
        | some i =>
          rw [es] at sh
          have eh := extreme_spec d (cs i) (cv i)
          cases ee : extreme d (cs i) with
          | none =>
            rw [ee] at eh
            obtain ⟨j,b⟩ := (ss i).mp sh.1
            have bad := eh j
            simp [b] at bad
          | some j =>
            rw [ee] at eh
            simp only [Option.some_bind,ee,Option.map_some,NeighborSpec]
            refine ⟨by simpa [member] using eh.1, ?_, ?_⟩
            · exact (after_parts _ _ _).mpr (.inl (by simpa using sh.2.1))
            · intro y ym later
              have hc := laterCluster y ym later
              have better := sh.2.2 _ ((ss (hi y)).mpr ⟨lo y,ym⟩) hc
              have pr := combine_preferred d i j (hi y) (lo y) better
                (fun e => eh.2 _ (by simpa only [member,e] using ym))
              simpa using pr

end CLRS.VEB.Proto
