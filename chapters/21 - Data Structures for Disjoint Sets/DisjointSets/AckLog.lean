import DisjointSets.AckSequence
import DisjointSets.ForestRank

namespace CLRS.DisjointSets.Ackermann

open Forest

theorem node_rank_log {s : State n} (vs : s.Valid) (mass : RankMass s) (x : Fin n) :
    s.rank x ≤ Nat.log 2 n := by
  obtain ⟨r,path,e⟩ := follow_total vs x (s.cap+1) (by omega)
  have w := follow_sound e
  have g := w.rank_le vs
  have b := root_rank_log mass w.root_eq
  omega

theorem bits_rank {s : State n} (vs : s.Valid) (mass : RankMass s) (x : Fin n) :
    s.rank x < 2^(Nat.log 2 (Nat.log 2 n) + 1) :=
  (node_rank_log vs mass x).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)

theorem log_rank_bound {s : State n} (vs : s.Valid) (mass : RankMass s) (x : Fin n) :
    s.rank x < A (alphaLog n) 1 := by
  have ne : n ≠ 0 := by
    intro e
    subst n
    exact Fin.elim0 x
  have p := alpha_spec (Nat.log 2 n + 1)
  unfold alphaLog
  rw [if_neg ne]
  exact (Nat.lt_succ_of_le (node_rank_log vs mass x)).trans_le p

theorem log_find_bundle {s t : State n} {x r : Fin n} {c : ℕ}
    (vs : s.Valid) (mass : RankMass s) (run : s.find x = some (t,r,c)) :
    t.Valid ∧ RankMass t ∧ Reach t.parent x r ∧
    c + forestPotential (alphaLog n) t ≤ forestPotential (alphaLog n) s + (alphaLog n+2) := by
  obtain ⟨valid, reach, _, _, rel⟩ := find_spec vs run
  exact ⟨valid,find_mass vs mass run,(rel _ _).mpr reach,
    forest_find vs (log_rank_bound vs mass) run⟩

theorem log_union_bundle {s t : State n} {x y : Fin n} {c : ℕ}
    (vs : s.Valid) (mass : RankMass s) (run : s.union x y = some (t,c)) :
    t.Valid ∧ RankMass t ∧
    c + forestPotential (alphaLog n) t ≤ forestPotential (alphaLog n) s + (3*alphaLog n+5) := by
  cases e : s.find x with
  | none => simp [State.union,e,Option.bind] at run
  | some out =>
    obtain ⟨s₁,a,c₁⟩ := out
    cases f : s₁.find y with
    | none => simp [State.union,e,f,Option.bind] at run
    | some out =>
      obtain ⟨s₂,b,c₂⟩ := out
      simp [State.union,e,f,Option.bind] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨vs₁,ms₁,wa,g⟩ := log_find_bundle vs mass e
      obtain ⟨vs₂,ms₂,wb,h⟩ := log_find_bundle vs₁ ms₁ f
      have wa₂ := (find_spec vs₁ f).2.2.2.2 x a |>.mpr wa
      obtain ⟨_,walkA⟩ := wa₂
      obtain ⟨_,walkB⟩ := wb
      have hl := forest_link (a:=alphaLog n) vs₂ walkA.root_eq walkB.root_eq
      exact ⟨link_valid vs₂ walkA.root_eq walkB.root_eq,
        link_mass ms₂ walkA.root_eq walkB.root_eq, by omega⟩

theorem steps_charge {P : State n → Prop} {a B : ℕ}
    (h : ∀ s t op c, P s → step s op = some (t,c) →
      P t ∧ c + forestPotential a t ≤ forestPotential a s + B)
    {s t : State n} {ops : List (Op n)} {c : ℕ} (vs : P s)
    (execute : runOps s ops = some (t,c)) :
    P t ∧ c + forestPotential a t ≤ forestPotential a s + ops.length*B := by
  induction ops generalizing s c with
  | nil =>
    simp [runOps] at execute
    obtain ⟨rfl,rfl⟩ := execute
    exact ⟨vs,by simp⟩
  | cons op ops ih =>
    cases e : step s op with
    | none => simp [runOps,e,Option.bind] at execute
    | some out =>
      obtain ⟨u,d⟩ := out
      cases g : runOps u ops with
      | none => simp [runOps,e,g,Option.bind] at execute
      | some out =>
        obtain ⟨v,f⟩ := out
        simp [runOps,e,g,Option.bind] at execute
        obtain ⟨rfl,rfl⟩ := execute
        obtain ⟨vu,first⟩ := h _ _ _ _ vs e
        obtain ⟨vt,later⟩ := ih vu g
        refine ⟨vt,?_⟩
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

theorem log_step_bound {s t : State n} {op : Op n} {c : ℕ}
    (vs : s.Valid ∧ RankMass s) (run : step s op = some (t,c)) :
    (t.Valid ∧ RankMass t) ∧
    c + forestPotential (alphaLog n) t ≤ forestPotential (alphaLog n) s + (3*alphaLog n+5) := by
  cases op with
  | union x y =>
    obtain ⟨vt,mt,b⟩ := log_union_bundle vs.1 vs.2 run
    exact ⟨⟨vt,mt⟩,b⟩
  | find x =>
    cases h : s.find x with
    | none => simp [step,h] at run
    | some out =>
      obtain ⟨u,r,k⟩ := out
      simp [step,h] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨vt,mt,_,charge⟩ := log_find_bundle vs.1 vs.2 h
      exact ⟨⟨vt,mt⟩,by omega⟩

/-- Exercise 21.4-6 with the rank bound and path compression applied to the
concrete forest, including the cost of the initial singleton creations. -/
theorem logarithmic_inverse_sequence_bound {n : ℕ} {ops : List (Op n)}
    {out : State n} {c : ℕ} (h : runOps (make n) ops = some (out,c)) :
    n+c ≤ (n+ops.length)*(3*alphaLog n+5) := by
  have b := (steps_charge (fun _ _ _ _ => log_step_bound)
    ⟨make_valid n,make_mass n⟩ h).2
  rw [forest_make,Nat.zero_add] at b
  rw [Nat.add_mul]
  have z : n ≤ n*(3*alphaLog n+5) := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ 3*alphaLog n+5 by omega)
  omega

theorem step_total {s : State n} (vs : s.Valid) (o : Op n) :
    ∃ t c, step s o = some (t,c) ∧ t.Valid := by
  cases o with
  | find x =>
    obtain ⟨t,r,c,e⟩ := find_total s vs x
    exact ⟨t,c,by simp [step,e], (find_spec vs e).1⟩
  | union x y =>
    obtain ⟨s₁,a,c₁,e⟩ := find_total s vs x
    have vs₁ := (find_spec vs e).1
    obtain ⟨s₂,b,c₂,f⟩ := find_total s₁ vs₁ y
    have h : s.union x y = some (s₂.link a b,c₁+c₂+1) := by
      simp [State.union,e,f,Option.bind]
    exact ⟨_,_,h,(union_spec vs h).1⟩

theorem run_total {s : State n} (vs : s.Valid) (ops : List (Op n)) :
    ∃ t c, runOps s ops = some (t,c) := by
  induction ops generalizing s with
  | nil => exact ⟨s,0,rfl⟩
  | cons o os ih =>
    obtain ⟨u,c,e,vu⟩ := step_total vs o
    obtain ⟨v,d,f⟩ := ih vu
    exact ⟨v,c+d,by simp [runOps,e,f,Option.bind]⟩

theorem disjoint_set_sequence_total (n : ℕ) (ops : List (Op n)) :
    ∃ t c, runOps (make n) ops = some (t,c) ∧
      n+c ≤ (n+ops.length)*(3*alpha n+5) ∧
      n+c ≤ (n+ops.length)*(3*alphaLog n+5) := by
  obtain ⟨t,c,e⟩ := run_total (make_valid n) ops
  exact ⟨t,c,e,disjoint_set_sequence_bound e,logarithmic_inverse_sequence_bound e⟩

end CLRS.DisjointSets.Ackermann
