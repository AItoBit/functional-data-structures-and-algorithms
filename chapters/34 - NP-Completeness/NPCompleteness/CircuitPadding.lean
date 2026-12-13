import NPCompleteness.CircuitCNF
import Mathlib.Data.List.Dedup

namespace CLRS.NPCompleteness.CircuitSAT

abbrev Padded (V : Type) := V ⊕ Fin 3

def oldLit (x : Literal V) : Literal (Padded V) := (.inl x.1,x.2)
def freshLit (i : Fin 3) (b : Bool) : Literal (Padded V) := (.inr i,b)

def padSmall : Clause V → CNF (Padded V)
  | [] => [
    [freshLit 0 false,freshLit 1 false,freshLit 2 false],
    [freshLit 0 false,freshLit 1 false,freshLit 2 true],
    [freshLit 0 false,freshLit 1 true,freshLit 2 false],
    [freshLit 0 false,freshLit 1 true,freshLit 2 true],
    [freshLit 0 true,freshLit 1 false,freshLit 2 false],
    [freshLit 0 true,freshLit 1 false,freshLit 2 true],
    [freshLit 0 true,freshLit 1 true,freshLit 2 false],
    [freshLit 0 true,freshLit 1 true,freshLit 2 true]]
  | [x] => [
    [oldLit x,freshLit 0 false,freshLit 1 false],
    [oldLit x,freshLit 0 false,freshLit 1 true],
    [oldLit x,freshLit 0 true,freshLit 1 false],
    [oldLit x,freshLit 0 true,freshLit 1 true]]
  | [x,y] => [
    [oldLit x,oldLit y,freshLit 0 false],
    [oldLit x,oldLit y,freshLit 0 true]]
  | x::y::z::zs => [(x::y::z::zs).map oldLit]

theorem oldLit_injective : Function.Injective (oldLit (V:=V)) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change (Sum.inl x,b) = (Sum.inl y,c) at h
  simpa using h

@[simp] theorem eval_oldLit (g : Padded V → Bool) (x : Literal V) :
    g (oldLit x).1 = (g ∘ Sum.inl) x.1 := rfl

theorem clause_map_old (g : Padded V → Bool) (c : Clause V) :
    Clause.Holds g (c.map oldLit) ↔ Clause.Holds (g ∘ Sum.inl) c := by
  induction c with
  | nil => simp
  | cons x xs ih => simp [ih,oldLit]

theorem padSmall_holds (g : Padded V → Bool) (c : Clause V) :
    (padSmall c).Holds g ↔ Clause.Holds (g ∘ Sum.inl) c := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · cases h0 : g (.inr 0) <;> cases h1 : g (.inr 1) <;> cases h2 : g (.inr 2) <;>
      simp [padSmall,freshLit,h0,h1,h2]
  · cases h0 : g (.inr 0) <;> cases h1 : g (.inr 1) <;>
      simp [padSmall,freshLit,oldLit,h0,h1]
  · cases h0 : g (.inr 0) <;> simp [padSmall,freshLit,oldLit,h0]
  · change CNF.Holds g [(x::y::z::zs).map oldLit] ↔ _
    simp only [cnf_cons,cnf_nil,and_true,clause_map_old]

private theorem padSmall_width {c : Clause V} (nd : c.Nodup) (h : c.length ≤ 3)
    {d : Clause (Padded V)} (hd : d ∈ padSmall c) : d.length = 3 ∧ d.Nodup := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · simp only [padSmall,List.mem_cons,List.mem_nil_iff,false_or,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [freshLit,List.nodup_cons]
  · simp only [padSmall,List.mem_cons,List.mem_nil_iff,false_or,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp [oldLit,freshLit,List.nodup_cons]
  · have ne : x ≠ y := by simpa [List.nodup_cons] using nd
    have ne' : oldLit x ≠ oldLit y := fun eq => ne (oldLit_injective eq)
    simp only [padSmall,List.mem_cons,List.mem_nil_iff,false_or,or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [ne',List.nodup_cons,oldLit,freshLit,Prod.ext_iff] at * <;> assumption
  · have e : d = (x::y::z::zs).map oldLit := by simpa [padSmall] using hd
    rw [e]
    have nil : zs = [] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at h; omega
    subst zs
    exact ⟨rfl,nd.map oldLit_injective⟩

def CNF.pad [DecidableEq V] (f : CNF V) : CNF (Padded V) :=
  f.flatMap (fun c => padSmall c.dedup)

theorem CNF.pad_holds [DecidableEq V] (f : CNF V) (g : Padded V → Bool) :
    f.pad.Holds g ↔ f.Holds (g ∘ Sum.inl) := by
  have dedup (c : Clause V) :
      Clause.Holds (g ∘ Sum.inl) c.dedup ↔ Clause.Holds (g ∘ Sum.inl) c := by
    simp [Clause.Holds,List.mem_dedup]
  constructor
  · intro h c hc
    apply (dedup c).mp
    apply (padSmall_holds _ _).mp
    intro d hd
    exact h d (List.mem_flatMap.mpr ⟨c,hc,hd⟩)
  · intro h d hd
    obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp hd
    exact (padSmall_holds _ _).mpr ((dedup c).mpr (h c hc)) d hd

theorem CNF.pad_sat [DecidableEq V] (f : CNF V) : f.pad.Sat ↔ f.Sat := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g ∘ Sum.inl,(f.pad_holds g).mp hg⟩
  · rintro ⟨a,ha⟩
    refine ⟨Sum.elim a (fun _ => false),?_⟩
    exact (f.pad_holds _).mpr ha

theorem CNF.pad_width [DecidableEq V] (f : CNF V)
    (h : ∀ c ∈ f, c.length ≤ 3) (d : Clause (Padded V)) (hd : d ∈ f.pad) :
    d.length = 3 ∧ d.Nodup := by
  obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp hd
  exact padSmall_width (List.nodup_dedup c) ((List.dedup_sublist c).length_le.trans (h c hc)) hd

theorem CNF.pad_size [DecidableEq V] (f : CNF V) : f.pad.length ≤ 8*f.length := by
  have local_bound (c : Clause V) : (padSmall c).length ≤ 8 := by
    rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ <;> simp [padSmall]
  induction f with
  | nil => simp [CNF.pad]
  | cons c cs ih =>
    have h := local_bound c.dedup
    simp only [CNF.pad,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

def Circuit.to3CNF [DecidableEq I] (c : Circuit I) : CNF (Padded (Wire I)) := c.toCNF.pad

theorem Circuit.to3CNF_correct [DecidableEq I] (c : Circuit I) : c.Sat ↔ c.to3CNF.Sat :=
  c.toCNF_correct.trans c.toCNF.pad_sat.symm

theorem Circuit.to3CNF_width [DecidableEq I] (c : Circuit I) (d : Clause (Padded (Wire I)))
    (h : d ∈ c.to3CNF) : d.length = 3 ∧ d.Nodup :=
  c.toCNF.pad_width (fun _ hc => (c.toCNF_width hc).2) d h

theorem Circuit.to3CNF_size [DecidableEq I] (c : Circuit I) :
    c.to3CNF.length ≤ 24*c.gates.length+8 := by
  have a := c.toCNF.pad_size
  have b := Nat.mul_le_mul_left 8 c.toCNF_clauses
  unfold Circuit.to3CNF
  omega

end CLRS.NPCompleteness.CircuitSAT
