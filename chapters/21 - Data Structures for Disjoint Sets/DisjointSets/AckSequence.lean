import DisjointSets.AckForest

namespace CLRS.DisjointSets.Ackermann

open Forest

def roots (s : State n) : Finset (Fin n) :=
  Finset.univ.filter fun x => s.parent x = x

@[simp] theorem roots_mem {s : State n} {x : Fin n} :
    x ∈ roots s ↔ s.parent x = x := by simp [roots]

def Accounted (s : State n) : Prop := s.cap + (roots s).card ≤ n

theorem make_accounted (n : ℕ) : Accounted (make n) := by
  simp [Accounted,roots,make]

theorem compress_roots {s : State n} {x r : Fin n} {ps : List (Fin n)}
    (w : Walk s.parent x r ps) : roots (compress s r ps) = roots s := by
  ext y
  simp only [roots_mem]
  by_cases hy : y ∈ ps
  · have ne := w.member_not_root hy
    have ry : r ≠ y := by
      intro e
      subst y
      exact ne w.root_eq
    simp [compress,hy,ry,ne]
  · simp [compress,hy]

theorem find_accounted {s t : State n} {x r : Fin n} {c : ℕ}
    (hs : Accounted s) (h : s.find x = some (t,r,c)) : Accounted t := by
  cases h₁ : follow s.parent (s.cap+1) x with
  | none => simp [State.find,h₁] at h
  | some out =>
    obtain ⟨r',ps⟩ := out
    simp [State.find,h₁] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    unfold Accounted at hs ⊢
    rw [compress_roots (follow_sound h₁)]
    exact hs

theorem roots_linkTo {s : State n} {x y : Fin n} {b : Bool} (ne : x ≠ y) :
    roots (linkTo s x y b) = (roots s).erase x := by
  ext z
  simp only [roots_mem,Finset.mem_erase,linkTo]
  by_cases eq : z = x
  · subst z; simp [Ne.symm ne]
  · simp [eq]

theorem link_accounted {s : State n} {x y : Fin n} (hs : Accounted s)
    (hx : s.parent x = x) (hy : s.parent y = y) : Accounted (s.link x y) := by
  have work {p q : Fin n} (ne : p ≠ q) (hp : s.parent p = p) (b : Bool) :
      Accounted (linkTo s p q b) := by
    have hm : p ∈ roots s := roots_mem.mpr hp
    have c := Finset.card_pos.mpr ⟨p,hm⟩
    unfold Accounted at hs ⊢
    rw [roots_linkTo ne, Finset.card_erase_of_mem hm]
    unfold linkTo
    cases b <;> simp <;> omega
  by_cases e : x = y
  · simpa [State.link,e] using hs
  · by_cases order : s.rank y < s.rank x
    · simpa [State.link,e,order] using work (Ne.symm e) hy false
    · simpa [State.link,e,order] using work e hx (s.rank x == s.rank y)

theorem rank_lt_n {s : State n} (vs : s.Valid) (as : Accounted s) (x : Fin n) : s.rank x < n := by
  obtain ⟨r,ps,run⟩ := follow_total vs x (s.cap+1) (by omega)
  have h := Finset.card_pos.mpr ⟨r,roots_mem.mpr ((follow_sound run).root_eq)⟩
  have u := vs.1 x
  unfold Accounted at as
  omega

theorem find_bundle {s t : State n} {x r : Fin n} {c : ℕ}
    (vs : s.Valid) (as : Accounted s) (run : s.find x = some (t,r,c)) :
    t.Valid ∧ Accounted t ∧ Reach t.parent x r ∧
    c + forestPotential (alpha n) t ≤ forestPotential (alpha n) s + (alpha n+2) := by
  obtain ⟨valid, reach, _, _, rel⟩ := find_spec vs run
  exact ⟨valid,find_accounted as run,(rel _ _).mpr reach,
    forest_find vs (fun z => (rank_lt_n vs as z).trans_le (alpha_spec n)) run⟩

theorem union_bundle {s t : State n} {x y : Fin n} {c : ℕ}
    (vs : s.Valid) (as : Accounted s) (run : s.union x y = some (t,c)) :
    t.Valid ∧ Accounted t ∧
    c + forestPotential (alpha n) t ≤ forestPotential (alpha n) s + (3*alpha n+5) := by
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
      obtain ⟨vs₁,as₁,wa,g⟩ := find_bundle vs as e
      obtain ⟨vs₂,as₂,wb,h⟩ := find_bundle vs₁ as₁ f
      have wa₂ := (find_spec vs₁ f).2.2.2.2 x a |>.mpr wa
      obtain ⟨_,walkA⟩ := wa₂
      obtain ⟨_,walkB⟩ := wb
      have hl := forest_link (a:=alpha n) vs₂ walkA.root_eq walkB.root_eq
      exact ⟨link_valid vs₂ walkA.root_eq walkB.root_eq,
        link_accounted as₂ walkA.root_eq walkB.root_eq, by omega⟩

inductive Op (n : ℕ)
  | find (x : Fin n)
  | union (x y : Fin n)

def step (s : State n) (op : Op n) : Option (State n × ℕ) :=
  match op with
  | .find x => (s.find x).map fun (t,_,c) => (t,c)
  | .union x y => s.union x y

theorem step_bound {s t : State n} {op : Op n} {c : ℕ}
    (vs : s.Valid) (as : Accounted s) (run : step s op = some (t,c)) :
    t.Valid ∧ Accounted t ∧
    c + forestPotential (alpha n) t ≤ forestPotential (alpha n) s + (3*alpha n+5) := by
  cases op with
  | union x y => exact union_bundle vs as run
  | find x =>
    cases h : s.find x with
    | none => simp [step,h] at run
    | some out =>
      obtain ⟨u,r,k⟩ := out
      simp [step,h] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨vt,at',_,charge⟩ := find_bundle vs as h
      exact ⟨vt,at',by omega⟩

def runOps (s : State n) : List (Op n) → Option (State n × ℕ)
  | [] => some (s,0)
  | op::ops => do
    let (t,c) ← step s op
    let (u,d) ← runOps t ops
    some (u,c+d)

theorem run_bound {s t : State n} {ops : List (Op n)} {c : ℕ}
    (vs : s.Valid) (as : Accounted s) (execute : runOps s ops = some (t,c)) :
    t.Valid ∧ Accounted t ∧
      c + forestPotential (alpha n) t ≤
        forestPotential (alpha n) s + ops.length*(3*alpha n+5) := by
  induction ops generalizing s c with
  | nil =>
    simp [runOps] at execute
    obtain ⟨rfl,rfl⟩ := execute
    exact ⟨vs,as,by simp⟩
  | cons op ops ih =>
    cases h : step s op with
    | none => simp [runOps,h,Option.bind] at execute
    | some out =>
      obtain ⟨u,d⟩ := out
      cases g : runOps u ops with
      | none => simp [runOps,h,g,Option.bind] at execute
      | some out =>
        obtain ⟨v,e⟩ := out
        simp [runOps,h,g,Option.bind] at execute
        obtain ⟨rfl,rfl⟩ := execute
        obtain ⟨vu,au,first⟩ := step_bound vs as h
        obtain ⟨vt,at',later⟩ := ih vu au g
        refine ⟨vt,at',?_⟩
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

/-- Theorem 21.14 for the executable operation sequence, with the singleton
creation cost included. Inputs use an initial phase of `n` MAKE-SETs. -/
theorem disjoint_set_sequence_bound {n : ℕ} {ops : List (Op n)} {out : State n} {c : ℕ}
    (h : runOps (make n) ops = some (out,c)) :
    n+c ≤ (n+ops.length)*(3*alpha n+5) := by
  have b := (run_bound (make_valid n) (make_accounted n) h).2.2
  rw [forest_make,Nat.zero_add] at b
  rw [Nat.add_mul]
  have z : n ≤ n*(3*alpha n+5) := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ 3*alpha n+5 by omega)
  omega

end CLRS.DisjointSets.Ackermann
