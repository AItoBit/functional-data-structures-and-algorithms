import DisjointSets.Depth
import DisjointSets.AckSequence

namespace CLRS.DisjointSets.Depth

open Forest (State)
open Ackermann (Accounted forestPotential alpha)

theorem project_find {s t : Weighted n} {x r : Fin n} {d : ℤ} {c : ℕ}
    (h : findDepth s x = some (t,r,d,c)) :
    s.forest.find x = some (t.forest,r,c) := by
  cases e : Forest.follow s.forest.parent (s.forest.cap+1) x with
  | none => simp [findDepth,e] at h
  | some out =>
    obtain ⟨r',path⟩ := out
    simp [findDepth,e] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp [Forest.State.find,e,compress]

theorem project_graft {s t : Weighted n} {x y : Fin n} {c : ℕ}
    (h : graft s x y = some (t,c)) :
    s.forest.union x y = some (t.forest,c) := by
  cases e : findDepth s x with
  | none => simp [graft,e] at h
  | some out =>
    obtain ⟨s₁,a,d₁,c₁⟩ := out
    cases f : findDepth s₁ y with
    | none => simp [graft,e,f] at h
    | some out =>
      obtain ⟨s₂,b,d₂,c₂⟩ := out
      by_cases good : a = b ∨ d₁ ≠ 0
      · simp [graft,e,f,good] at h
      · simp [graft,e,f,good] at h
        obtain ⟨rfl,rfl⟩ := h
        have ne : a ≠ b := fun e => good (.inl e)
        simp [Forest.State.union,project_find e,project_find f,link_forest _ _ _ _ ne]

inductive Op (n : ℕ)
  | find (x : Fin n)
  | graft (x y : Fin n)

def step (s : Weighted n) : Op n → Option (Weighted n × ℕ)
  | .find x => (findDepth s x).map fun (t,_,_,c) => (t,c)
  | .graft x y => graft s x y

theorem step_bound {s t : Weighted n} {op : Op n} {c : ℕ}
    (v : s.forest.Valid) (account : Accounted s.forest) (run : step s op = some (t,c)) :
    t.forest.Valid ∧ Accounted t.forest ∧
      c + forestPotential (alpha n) t.forest ≤ forestPotential (alpha n) s.forest + (3*alpha n+5) := by
  cases op with
  | graft x y => exact Ackermann.union_bundle v account (project_graft run)
  | find x =>
    cases h : findDepth s x with
    | none => simp [step,h] at run
    | some out =>
      obtain ⟨t',r,d,c'⟩ := out
      simp [step,h] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨vt,at',_,charge⟩ := Ackermann.find_bundle v account (project_find h)
      exact ⟨vt,at',by omega⟩

def run (s : Weighted n) : List (Op n) → Option (Weighted n × ℕ)
  | [] => some (s,0)
  | x::xs => do
    let (t,c) ← step s x
    let (u,d) ← run t xs
    some (u,c+d)

theorem run_bound {s t : Weighted n} {ops : List (Op n)} {c : ℕ}
    (v : s.forest.Valid) (account : Accounted s.forest) (h : run s ops = some (t,c)) :
    t.forest.Valid ∧ Accounted t.forest ∧
      c + forestPotential (alpha n) t.forest ≤
        forestPotential (alpha n) s.forest + ops.length*(3*alpha n+5) := by
  induction ops generalizing s c with
  | nil =>
    simp [run] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨v,account,by simp⟩
  | cons x xs ih =>
    cases a : step s x with
    | none => simp [run,a] at h
    | some out =>
      obtain ⟨u,i⟩ := out
      cases b : run u xs with
      | none => simp [run,a,b] at h
      | some out =>
        obtain ⟨w,j⟩ := out
        simp [run,a,b] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨vu,au,hu⟩ := step_bound v account a
        obtain ⟨vw,aw,hw⟩ := ih vu au b
        refine ⟨vw,aw,?_⟩
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

/-- Include the n singleton initializations, charging a constant per
mutable node visit, offset update, and rank-directed link. -/
theorem initialized_bound {ops : List (Op n)} {t : Weighted n} {c : ℕ}
    (h : run (make n) ops = some (t,c)) :
    n+c ≤ n+ops.length*(3*alpha n+5) := by
  obtain ⟨_,_,a⟩ := run_bound (Forest.make_valid n) (Ackermann.make_accounted n) h
  have b : forestPotential (alpha n) (make n).forest = 0 := Ackermann.forest_make _ _
  omega

end CLRS.DisjointSets.Depth
