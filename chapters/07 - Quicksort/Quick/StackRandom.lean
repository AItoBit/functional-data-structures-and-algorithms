import Quick.Stack
import Quick.CoreSort

/-! # Pivot choices indexed by active range

Use the same pivot tape in both execution orders. A pivot choice for one
range cannot inspect another range or depend on when it is visited. This
covers independent uniform choices assigned to ranges before execution. -/
namespace CLRS.Quick.Stack

open Core
variable {α : Type*} [LinearOrder α]

abbrev Tape := ℕ → ℕ → ℕ

def step (T : Tape) (p r : ℕ) (A : Arr α) :=
  if h : p ≤ r then randomPartition p r A (select (fun p r _ => T p r) p r A h)
  else (p,A)

theorem step_spec (T : Tape) (p r : ℕ) (A : Arr α) (h : p ≤ r) :
    let z := step T p r A
    Parted p z.1 r z.2 ∧ Permutes p r A z.2 := by
  rw [step,dif_pos h]
  obtain ⟨a,_,b⟩ := randomPartition_spec p r A h
    (select (fun p r _ => T p r) p r A h)
  exact ⟨a,b⟩

def runBy (T : Tape) (shorter : Bool) (p r : ℕ) (A : Arr α) (frame peak cost : ℕ) : Report α :=
  if h : 0 < p ∧ p < r then
    let z := step T p r A
    have _hz := (step_spec T p r A h.2.le).1
    if smallRight shorter p z.1 r then
      let B := runBy T shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      runBy T shorter p (z.1-1) B.out frame B.depth B.cost
    else
      let B := runBy T shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      runBy T shorter (z.1+1) r B.out frame B.depth B.cost
  else ⟨A,peak,cost⟩
termination_by len p r
decreasing_by all_goals unfold len; have := _hz.1; have := _hz.2.1; omega

def Agree (p r : ℕ) (A B : Arr α) := ∀ i, p ≤ i → i ≤ r → A i = B i

omit [LinearOrder α] in
theorem Agree.sub {p r s t : ℕ} {A B : Arr α} (h : Agree p r A B) (a : p ≤ s) (b : t ≤ r) :
    Agree s t A B := fun i i₁ i₂ => h i (a.trans i₁) (i₂.trans b)

omit [LinearOrder α] in
theorem Agree.swap {p r i j : ℕ} {A B : Arr α}
    (h : Agree p r A B) (ip : p ≤ i) (ir : i ≤ r) (jp : p ≤ j) (jr : j ≤ r) :
    Agree p r (swap A i j) (swap B i j) := by
  intro k kp kr
  by_cases e : k = i
  · subst k; simpa using h j jp jr
  · by_cases d : k = j
    · subst k; simpa using h i ip ir
    · rw [swap_other A e d,swap_other B e d]
      exact h k kp kr

theorem scan_agree {p r i j f : ℕ} {x : α} {A B : Arr α} (h : Agree p r A B)
    (ip : p ≤ i) (ij : i ≤ j) (jr : j+f ≤ r) :
    let a := scan r x f i j A
    let b := scan r x f i j B
    a.1 = b.1 ∧ a.1 ≤ j+f ∧ p ≤ a.1 ∧ Agree p r a.2 b.2 := by
  induction f generalizing i j A B with
  | zero => exact ⟨rfl,ij,ip,h⟩
  | succ f ih =>
    rw [scan,scan,h j (by omega) (by omega)]
    rw [show j+(f+1) = j+1+f by omega]
    split
    · exact ih (i:=i+1) (j:=j+1) (h.swap (i:=i) (j:=j) ip (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    · exact ih (i:=i) (j:=j+1) h ip (by omega) (by omega)

theorem partition_agree {p r : ℕ} {A B : Arr α} (h : Agree p r A B) (pr : p ≤ r) :
    (partition p r A).1 = (partition p r B).1 ∧
      Agree p r (partition p r A).2 (partition p r B).2 := by
  unfold partition
  rw [h r pr le_rfl]
  let a := scan r (B r) (r-p) p p A
  let b := scan r (B r) (r-p) p p B
  obtain ⟨e,ar,ap,ha⟩ := scan_agree (i:=p) (j:=p) (f:=r-p) (x:=B r) h le_rfl le_rfl (by omega)
  change a.1 = b.1 ∧ Agree p r (swap a.2 a.1 r) (swap b.2 b.1 r)
  refine ⟨e,?_⟩
  rw [← e]
  change a.1 ≤ p+(r-p) at ar
  exact ha.swap ap (by omega) pr le_rfl

theorem step_agree (T : Tape) {p r : ℕ} {A B : Arr α} (h : Agree p r A B) (pr : p ≤ r) :
    (step T p r A).1 = (step T p r B).1 ∧
      Agree p r (step T p r A).2 (step T p r B).2 := by
  simp only [step,dif_pos pr,randomPartition]
  have se : select (fun p r (_ : Arr α) => T p r) p r A pr =
      select (fun p r (_ : Arr α) => T p r) p r B pr := rfl
  rw [se]
  let k := p+(select (fun p r (_ : Arr α) => T p r) p r B pr).val
  have hk : k ≤ r := by
    have := (select (fun p r (_ : Arr α) => T p r) p r B pr).isLt
    unfold k
    omega
  exact partition_agree (h.swap (by omega) hk pr le_rfl) pr

/-- A comparison count tree, built with the two child arrays as they
stand just after the parent partition. -/
def budget (T : Tape) (p r : ℕ) (A : Arr α) : ℕ :=
  if h : 0 < p ∧ p < r then
    let z := step T p r A
    have _hz := (step_spec T p r A h.2.le).1
    r-p + budget T p (z.1-1) z.2 + budget T (z.1+1) r z.2
  else 0
termination_by len p r
decreasing_by all_goals unfold len; have := _hz.1; have := _hz.2.1; omega

theorem budget_agree (T : Tape) (p r : ℕ) (A B : Arr α) (h : Agree p r A B) :
    budget T p r A = budget T p r B := by
  rw [budget,budget]
  split
  · rename_i e
    dsimp only
    let z := step T p r A
    let b := step T p r B
    have hz := (step_spec T p r A e.2.le).1
    change Parted p z.1 r z.2 at hz
    obtain ⟨q,hs⟩ := step_agree T h e.2.le
    change z.1 = b.1 at q
    change Agree p r z.2 b.2 at hs
    change r-p+budget T p (z.1-1) z.2+budget T (z.1+1) r z.2 =
      r-p+budget T p (b.1-1) b.2+budget T (b.1+1) r b.2
    rw [← q,budget_agree T p (z.1-1) z.2 b.2 (hs.sub le_rfl (by have := hz.2.1; omega)),
      budget_agree T (z.1+1) r z.2 b.2 (hs.sub (by have := hz.1; omega) le_rfl)]
  · rename_i e
    rfl
termination_by len p r
decreasing_by all_goals have := hz.1; have := hz.2.1; dsimp [z] at *; unfold len; omega

theorem runBy_spec (T : Tape) (shorter : Bool) (p r : ℕ) (hp : 0 < p) (A : Arr α)
    (frame peak cost : ℕ) :
    let B := runBy T shorter p r A frame peak cost
    Ordered p r B.out ∧ Permutes p r A B.out := by
  rw [runBy]
  split
  · rename_i h
    let z := step T p r A
    obtain ⟨part,per⟩ := step_spec T p r A h.2.le
    have zp := part.1
    have zr := part.2.1
    change p ≤ z.1 at zp
    change z.1 ≤ r at zr
    dsimp only
    split
    · let B := runBy T shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨o,b⟩ := runBy_spec T shorter (z.1+1) r (by omega) z.2
        (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨u,c⟩ := runBy_spec T shorter p (z.1-1) hp B.out frame B.depth B.cost
      exact ⟨glue_right hp part b c o u, per.trans ((b.mono (by omega) le_rfl).trans
        (c.mono le_rfl (by omega)))⟩
    · let B := runBy T shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨o,b⟩ := runBy_spec T shorter p (z.1-1) hp z.2
        (frame+1) (max peak (frame+1)) (cost+r-p)
      obtain ⟨u,c⟩ := runBy_spec T shorter (z.1+1) r (by omega) B.out frame B.depth B.cost
      exact ⟨glue hp part b c o u, per.trans ((b.mono le_rfl (by omega)).trans
        (c.mono (by omega) le_rfl))⟩
  · rename_i h
    refine ⟨fun i j a b c => ?_,Permutes.refl p r A⟩
    have : i = j := by omega
    subst j
    exact le_rfl
termination_by len p r
decreasing_by all_goals unfold len; omega

end CLRS.Quick.Stack
