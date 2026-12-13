import DisjointSets.Forest

namespace CLRS.DisjointSets.Forest

/-- Exercise 21.3-2. The loop retains the visited nodes in reverse order,
so every recursive call is in tail position. -/
def followIter (p : Fin n → Fin n) : ℕ → Fin n → List (Fin n) →
    Option (Fin n × List (Fin n))
  | 0, _, _ => none
  | fuel+1, x, acc =>
    if p x = x then some (x,acc.reverse)
    else followIter p fuel (p x) (x::acc)

theorem followIter_spec (p : Fin n → Fin n) (fuel : ℕ) (x : Fin n) (acc : List (Fin n)) :
    followIter p fuel x acc = (follow p fuel x).map (fun (r,xs) => (r,acc.reverse ++ xs)) := by
  induction fuel generalizing x acc with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : p x = x
    · simp [followIter,follow,h]
    · simp only [followIter,follow,if_neg h,ih]
      cases follow p fuel (p x) with
      | none => rfl
      | some o =>
        obtain ⟨r,xs⟩ := o
        simp [List.reverse_cons,List.append_assoc]

def State.findIter (s : State n) (x : Fin n) : Option (State n × Fin n × ℕ) :=
  (followIter s.parent (s.cap+1) x []).map fun (r,path) => (compress s r path,r,path.length+1)

theorem findIter_eq (s : State n) (x : Fin n) : s.findIter x = s.find x := by
  unfold State.findIter State.find
  rw [followIter_spec]
  cases follow s.parent (s.cap+1) x with
  | none => rfl
  | some out =>
    obtain ⟨r,xs⟩ := out
    simp

theorem find_cost_rank {s s' : State n} {x r : Fin n} {c : ℕ}
    (hs : s.Valid) (h : s.find x = some (s',r,c)) :
    s.rank x + c ≤ s.rank r + 1 := by
  cases e : follow s.parent (s.cap+1) x with
  | none => simp [State.find,e] at h
  | some out =>
    obtain ⟨r',xs⟩ := out
    simp [State.find,e] at h
    obtain ⟨es,er,ec⟩ := h
    subst r
    subst c
    have le := (follow_sound e).rank_le hs
    omega

/-- Exercise 21.3-1 uses the 16 slots from Exercise 21.2-2.
Indices are zero-based in the program, but the result is one-based. -/
def exerciseUnions : List (Fin 16 × Fin 16) :=
  [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),
   (0,2),(4,6),(8,10),(12,14),(0,4),(10,12),(0,9)]

def runUnions : State n → List (Fin n × Fin n) → Option (State n)
  | s, [] => some s
  | s, (x,y)::rest => (s.union x y).bind fun (u,_) => runUnions u rest

def exerciseProgram : Option (ℕ × ℕ) := do
  let s ← runUnions (make 16) exerciseUnions
  let (s₁,a,_) ← s.find 1
  let (_,b,_) ← s₁.find 8
  some (a.val+1,b.val+1)

theorem exercise_answer : exerciseProgram = some (16,16) := by decide

end CLRS.DisjointSets.Forest
