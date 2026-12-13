import Mathlib.Data.List.Basic

namespace CLRS.DisjointSets.Depth.Naive

structure State where
  size : ℕ
  parent : ℕ → ℕ

def empty : State := ⟨0,id⟩

def makeTree (s : State) : State :=
  ⟨s.size+1,fun x => if x = s.size then x else s.parent x⟩

def graft (s : State) (root target : ℕ) : State :=
  {s with parent := fun x => if x = root then target else s.parent x}

def find (parent : ℕ → ℕ) : ℕ → ℕ → Option ℕ × ℕ
  | 0,_ => (none,0)
  | fuel+1,x =>
    if parent x = x then (some 0,1)
    else let out := find parent fuel (parent x)
         (out.1.map (·+1),out.2+1)

theorem find_bound (parent : ℕ → ℕ) (fuel x : ℕ) : (find parent fuel x).2 ≤ fuel := by
  induction fuel generalizing x with
  | zero => rfl
  | succ f ih =>
    by_cases h : parent x = x
    · simp [find,h]
    · simpa [find,h] using Nat.succ_le_succ (ih (parent x))

inductive Op
  | make
  | graft (root target : ℕ)
  | find (x : ℕ)

def step (s : State) : Op → State × ℕ
  | .make => (makeTree s,1)
  | .graft x y => (graft s x y,1)
  | .find x => (s,(find s.parent (s.size+1) x).2)

def run (s : State) : List Op → State × ℕ
  | [] => (s,0)
  | x::xs =>
    let localResult := step s x
    let tail := run localResult.1 xs
    (tail.1,localResult.2+tail.2)

theorem step_size (s : State) (o : Op) : (step s o).1.size ≤ s.size+1 := by
  cases o <;> simp [step,makeTree,graft]

theorem step_cost (s : State) (o : Op) : (step s o).2 ≤ s.size+1 := by
  cases o with
  | make => simp [step]
  | graft x y => simp [step]
  | find x => exact find_bound s.parent (s.size+1) x

theorem upper (s : State) (ops : List Op) (m : ℕ) (room : s.size+ops.length ≤ m) :
    (run s ops).2 ≤ ops.length*(m+1) := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    have sz := step_size s x
    have sc := step_cost s x
    have t := ih (step s x).1 (by simp only [List.length_cons] at room; omega)
    simp only [run,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def makeMany : ℕ → State
  | 0 => empty
  | n+1 => makeTree (makeMany n)

theorem made (n : ℕ) : (makeMany n).size = n ∧ (makeMany n).parent = id := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    simp [makeMany,makeTree,a,b]
    rfl

/-- Attach node k to k−1 in increasing k order, for 1 ≤ k ≤ n. Each
grafted node is a fresh component and the target already lies on the chain. -/
def chainLinks : ℕ → State → State
  | 0,s => s
  | n+1,s => graft (chainLinks n s) (n+1) n

theorem chain_size (n : ℕ) (s : State) : (chainLinks n s).size = s.size := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chainLinks,graft,ih]

theorem chain_parent (n x : ℕ) (s : State) (zero : s.parent 0 = 0)
    (hx : x ≤ n) : (chainLinks n s).parent x = x-1 := by
  induction n with
  | zero =>
    have e : x = 0 := by omega
    simpa [e,chainLinks] using zero
  | succ n ih =>
    by_cases e : x = n+1
    · simp [chainLinks,graft,e]
    · simpa [chainLinks,graft,e] using ih (by omega)

theorem chain_untouched (n x : ℕ) (s : State) (hx : n < x) :
    (chainLinks n s).parent x = s.parent x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : x ≠ n+1 := by omega
    simpa [chainLinks,graft,e] using ih (by omega)

theorem find_pred (p : ℕ → ℕ) (x fuel : ℕ) (hp : ∀ i ≤ x, p i = i-1)
    (hf : x < fuel) : find p fuel x = (some x,x+1) := by
  induction x generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      have e := hp 0 (by omega)
      simp [find,e]
  | succ x ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have e : p (x+1) = x := by simpa using hp (x+1) (by omega)
      have rec := ih f (fun i h => hp i (Nat.le_succ_of_le h)) (by omega)
      simp [find,e,Nat.ne_of_lt (Nat.lt_succ_self x),rec]

def chain (n : ℕ) : State := chainLinks n (makeMany (n+1))

theorem chain_query (n : ℕ) : find (chain n).parent ((chain n).size+1) n = (some n,n+1) := by
  obtain ⟨size,parent⟩ := made (n+1)
  apply find_pred
  · intro i hi
    apply chain_parent n i _ _ hi
    rw [parent]
    rfl
  · simp [chain,chain_size,size]; omega

def script (n : ℕ) : List Op :=
  List.replicate (n+1) .make ++
    (List.range n).map (fun i => .graft (i+1) i) ++
    List.replicate (n+1) (.find n)

theorem script_length (n : ℕ) : (script n).length = 3*n+2 := by simp [script]; omega

theorem run_append (s : State) (a b : List Op) :
    run s (a++b) = ((run (run s a).1 b).1,(run s a).2+(run (run s a).1 b).2) := by
  induction a generalizing s with
  | nil => simp [run]
  | cons o a ih => simp [run,ih,Nat.add_assoc]

theorem run_makes (n : ℕ) :
    run empty (List.replicate n Op.make) = (makeMany n,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',run_append,ih]
    simp [run,step,makeMany]

theorem run_links (s : State) (n : ℕ) :
    run s ((List.range n).map (fun i => .graft (i+1) i)) = (chainLinks n s,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,run_append,ih]
    simp [run,step,chainLinks]

theorem run_reads (n reps : ℕ) :
    run (chain n) (List.replicate reps (.find n)) = (chain n,reps*(n+1)) := by
  induction reps with
  | zero => simp [run]
  | succ reps ih =>
    rw [List.replicate_succ,run]
    simp only [step]
    rw [chain_query,ih]
    simp [Nat.succ_mul,Nat.add_comm]

/-- Concrete insertion, graft, and query sequence of quadratic work. -/
theorem script_cost (n : ℕ) :
    (run empty (script n)).2 = (n+1) + n + (n+1)*(n+1) := by
  have e := congrArg Prod.snd (run_reads n (n+1))
  simp only [chain,Prod.snd] at e
  simp [script,run_append,run_makes,run_links,e,Nat.add_assoc]

theorem script_quadratic (n : ℕ) :
    (script n).length * (script n).length ≤ 9 * (run empty (script n)).2 := by
  rw [script_length,script_cost]
  calc
    _ ≤ (3*(n+1))*(3*(n+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 9*((n+1)*(n+1)) := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 3 (n+1) 3, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- Before installing the next chain edge, its source is still isolated
and the target follows the existing predecessor chain. -/
theorem next_edge (n : ℕ) :
    let s := chainLinks n (makeMany (n+2))
    s.parent (n+1) = n+1 ∧ find s.parent (n+2) n = (some n,n+1) := by
  have hp := (made (n+2)).2
  constructor
  · rw [chain_untouched _ _ _ (by omega),hp]
    rfl
  · exact find_pred _ _ _ (fun i hi => chain_parent n i _ (by rw [hp]; rfl) hi) (by omega)

end CLRS.DisjointSets.Depth.Naive
