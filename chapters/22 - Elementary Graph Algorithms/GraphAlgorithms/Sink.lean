import GraphAlgorithms.Representation

namespace CLRS.GraphAlgorithms.Representation

def IsSink (g : Matrix n) (s : Fin n) : Prop :=
  (∀ v, g s v = false) ∧ (∀ v, v ≠ s → g v s = true)

/-- A positive arc eliminates its source; a negative answer between
distinct vertices eliminates its target. The surviving candidate still
has to pass the row and column checks. -/
def candidate (g : Matrix n) (c : Fin n) : List (Fin n) → Fin n
  | [] => c
  | z :: zs =>
    candidate g (if c = z || g c z then z else c) zs

def verify (g : Matrix n) (c : Fin n) : Bool :=
  (List.finRange n).all fun v => !(g c v) && (v == c || g v c)

def sink (g : Matrix n) : Option (Fin n) := do
  let c ← (List.finRange n).head?
  let s := candidate g c (List.finRange n).tail
  if verify g s then some s else none

theorem verify_correct (g : Matrix n) (c : Fin n) : verify g c = true ↔ IsSink g c := by
  simp only [verify,List.all_eq_true,List.mem_finRange,true_imp_iff,Bool.and_eq_true,
    Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq,IsSink]
  constructor
  · intro h
    exact ⟨fun v => (h v).1,fun v ne => ((h v).2).resolve_left ne⟩
  · intro h v
    exact ⟨h.1 v,by by_cases eq : v = c; exact .inl eq; exact .inr (h.2 v eq)⟩

theorem surviving (g : Matrix n) (s c : Fin n) (xs : List (Fin n))
    (ok : IsSink g s) (h : s ∈ c::xs) : candidate g c xs = s := by
  induction xs generalizing c with
  | nil => simpa [candidate,eq_comm] using h
  | cons z zs ih =>
    rw [candidate]
    apply ih
    rcases List.mem_cons.mp h with e | e
    · subst c
      by_cases ne : s = z
      · simp [ne]
      · simp [ne,ok.1 z]
    · rcases List.mem_cons.mp e with e | e
      · subst z
        by_cases ne : c = s
        · simp [ne]
        · simp [ne,ok.2 c ne]
      · exact List.mem_cons_of_mem _ e

theorem sink_correct (g : Matrix n) (s : Fin n) : sink g = some s ↔ IsSink g s := by
  have sm : s ∈ List.finRange n := List.mem_finRange s
  cases h : List.finRange n with
  | nil => simp [h] at sm
  | cons c xs =>
    rw [h] at sm
    constructor
    · intro out
      simp only [sink,h,List.head?_cons, List.tail_cons, Option.bind_eq_bind, Option.bind] at out
      split at out
      · rename_i v
        obtain rfl := Option.some.inj out
        exact (verify_correct _ _).mp v
      · contradiction
    · intro ok
      have e := surviving g s c xs ok sm
      simp [sink,h,e,(verify_correct g s).mpr ok]

/-- At most one probe for each comparison and two probes per verification
vertex, including the diagonal check. -/
def sinkProbeBudget (n : ℕ) := n-1 + 2*n

theorem sinkProbe_linear (n : ℕ) : sinkProbeBudget n ≤ 3*n := by
  unfold sinkProbeBudget
  omega

end CLRS.GraphAlgorithms.Representation
