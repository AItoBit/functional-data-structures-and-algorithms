import NPCompleteness.CircuitCNF
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic

namespace CLRS.NPCompleteness.CircuitSAT.TwoSAT

abbrev L (n : ℕ) := Literal (Fin n)
abbrev F (n : ℕ) := List (L n × L n)

private def flip (l : L n) : L n := (l.1,!l.2)
@[simp] private theorem flip_flip (l : L n) : flip (flip l) = l := by
  rcases l with ⟨i,b⟩
  cases b <;> rfl

def Formula (f : F n) : CNF (Fin n) := f.map fun (a,b) => [a,b]

def Arc (f : F n) (a b : L n) : Prop :=
  (flip a,b) ∈ f ∨ (b,flip a) ∈ f

inductive Reach (f : F n) : L n → L n → Prop
  | refl (a : L n) : Reach f a a
  | arc {a b} : Arc f a b → Reach f a b
  | trans {a b c} : Reach f a b → Reach f b c → Reach f a c

private theorem anti_arc {f : F n} {a b : L n} (h : Arc f a b) : Arc f (flip b) (flip a) := by
  simpa [Arc,or_comm] using h

theorem reach_contrapositive {f : F n} {a b : L n} (h : Reach f a b) :
    Reach f (flip b) (flip a) := by
  induction h with
  | refl l => exact .refl _
  | arc e => exact .arc (anti_arc e)
  | trans _ _ ha hb => exact .trans hb ha

private theorem flip_truth (v : Fin n → Bool) (a : L n) :
    v (flip a).1 = (flip a).2 ↔ ¬ v a.1 = a.2 := by
  rcases a with ⟨i,b⟩
  cases b <;> cases h : v i <;> simp [flip,h]

theorem arc_preserves {f : F n} {a b : L n} {v : Fin n → Bool}
    (sat : (Formula f).Holds v) (e : Arc f a b) (h : v a.1 = a.2) : v b.1 = b.2 := by
  rcases e with e | e
  · have c := sat [flip a,b] (List.mem_map.2 ⟨(flip a,b),e,rfl⟩)
    simp only [clause_cons,clause_nil,or_false] at c
    exact c.resolve_left (fun k => (flip_truth v a).mp k h)
  · have c := sat [b,flip a] (List.mem_map.2 ⟨(b,flip a),e,rfl⟩)
    simp only [clause_cons,clause_nil,or_false] at c
    exact c.resolve_right (fun k => (flip_truth v a).mp k h)

theorem reach_preserves {f : F n} {a b : L n} {v : Fin n → Bool}
    (sat : (Formula f).Holds v) (e : Reach f a b) (h : v a.1 = a.2) : v b.1 = b.2 := by
  induction e with
  | refl => exact h
  | arc e => exact arc_preserves sat e h
  | trans _ _ ih ih' => exact ih' (ih h)

private noncomputable def forward (f : F n) (a : L n) : Finset (L n) :=
  by classical exact Finset.univ.filter (Reach f a)

private noncomputable def component (f : F n) (a : L n) : Finset (L n) :=
  by classical exact Finset.univ.filter (fun b => Reach f a b ∧ Reach f b a)

@[simp] private theorem mem_forward (f : F n) (a b : L n) :
    b ∈ forward f a ↔ Reach f a b := by classical simp [forward]

@[simp] private theorem mem_component (f : F n) (a b : L n) :
    b ∈ component f a ↔ Reach f a b ∧ Reach f b a := by classical simp [component]

private theorem forward_subset {f : F n} {a b : L n} (e : Reach f a b) :
    forward f b ⊆ forward f a := by
  intro c hc
  exact (mem_forward _ _ _).mpr (.trans e ((mem_forward _ _ _).mp hc))

private theorem forward_lt {f : F n} {a b : L n} (e : Reach f a b) (ne : ¬ Reach f b a) :
    (forward f b).card < (forward f a).card := by
  apply Finset.card_lt_card
  have ha : a ∈ forward f a := (mem_forward _ _ _).2 (.refl _)
  have hn : a ∉ forward f b := fun h => ne ((mem_forward _ _ _).1 h)
  exact Finset.ssubset_iff_subset_ne.mpr ⟨forward_subset e,fun q => hn (q.symm ▸ ha)⟩

private theorem component_eq {f : F n} {a b : L n} (e : Reach f a b) (h : Reach f b a) :
    component f a = component f b := by
  ext c
  simp only [mem_component]
  exact ⟨fun ⟨i,j⟩ => ⟨.trans h i,.trans j e⟩,fun ⟨i,j⟩ => ⟨.trans e i,.trans j h⟩⟩

private def code (a : L n) : ℕ := 2*a.1.val+if a.2 then 1 else 0

private theorem code_lt (a : L n) : code a < 2*n+1 := by
  unfold code
  split <;> have := a.1.isLt <;> omega

private theorem code_injective : Function.Injective (code (n:=n)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ e
  cases p <;> cases q <;> simp [code] at e ⊢ <;> (try omega)

private theorem component_nonempty (f : F n) (a : L n) :
    ((component f a).image code).Nonempty :=
  ⟨code a,Finset.mem_image_of_mem _ ((mem_component _ _ _).mpr ⟨.refl _,.refl _⟩)⟩

private noncomputable def componentID (f : F n) (a : L n) : ℕ :=
  ((component f a).image code).min' (component_nonempty f a)

private theorem componentID_mem (f : F n) (a : L n) :
    ∃ b ∈ component f a, code b = componentID f a :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

private theorem componentID_lt (f : F n) (a : L n) : componentID f a < 2*n+1 := by
  obtain ⟨b,_,h⟩ := componentID_mem f a
  rw [← h]
  exact code_lt b

private theorem componentID_eq_reach {f : F n} {a b : L n}
    (h : componentID f a = componentID f b) : Reach f a b ∧ Reach f b a := by
  obtain ⟨i,hi,ei⟩ := componentID_mem f a
  obtain ⟨j,hj,ej⟩ := componentID_mem f b
  have e : i = j := code_injective (ei.trans (h.trans ej.symm))
  subst j
  obtain ⟨ai,ia⟩ := (mem_component _ _ _).mp hi
  obtain ⟨bi,ib⟩ := (mem_component _ _ _).mp hj
  exact ⟨.trans ai ib,.trans bi ia⟩

private noncomputable def rank (f : F n) (a : L n) : ℕ :=
  (forward f a).card*(2*n+1)+componentID f a

private theorem rank_lt {f : F n} {a b : L n} (h : (forward f a).card < (forward f b).card) :
    rank f a < rank f b := by
  have e := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt h)
  calc
    rank f a < ((forward f a).card+1)*(2*n+1) := by
      unfold rank
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_lt_add_left (componentID_lt f a) _
    _ ≤ (forward f b).card*(2*n+1) := e
    _ ≤ rank f b := Nat.le_add_right _ _

private theorem rank_decreases {f : F n} {a b : L n} (h : Reach f a b) :
    rank f b ≤ rank f a := by
  by_cases r : Reach f b a
  · have q := Finset.Subset.antisymm (forward_subset r) (forward_subset h)
    unfold rank componentID
    simp [q,component_eq h r]
  · exact (rank_lt (forward_lt h r)).le

private theorem rank_eq_reach {f : F n} {a b : L n} (e : rank f a = rank f b) :
    Reach f a b ∧ Reach f b a := by
  have same := Nat.le_antisymm
    (le_of_not_gt (fun lt => (ne_of_lt (rank_lt lt)) e.symm))
    (le_of_not_gt (fun lt => (ne_of_lt (rank_lt lt)) e))
  unfold rank at e
  rw [same] at e
  exact componentID_eq_reach (Nat.add_left_cancel e)

private theorem rank_assignment (f : F n)
    (consistent : ∀ a, ¬ (Reach f a (flip a) ∧ Reach f (flip a) a)) :
    ∃ v : Fin n → Bool, ∀ a : L n, v a.1 = a.2 ↔ rank f a < rank f (flip a) := by
  classical
  let v : Fin n → Bool := fun i => decide (rank f (i,true) < rank f (i,false))
  refine ⟨v,fun a => ?_⟩
  rcases a with ⟨i,p⟩
  have ne : rank f (i,true) ≠ rank f (i,false) :=
    fun e => consistent (i,true) (rank_eq_reach e)
  cases p
  · simp [v,flip,decide_eq_false_iff_not]
    omega
  · simp [v,flip]

/-- A 2-CNF formula is satisfiable exactly when no literal is mutually
reachable with its complement in the implication graph. -/
theorem satisfiable_iff (f : F n) :
    (Formula f).Sat ↔ ∀ a, ¬ (Reach f a (flip a) ∧ Reach f (flip a) a) := by
  constructor
  · rintro ⟨v,sat⟩ a ⟨ha,hb⟩
    by_cases h : v a.1 = a.2
    · exact (flip_truth v a).mp (reach_preserves sat ha h) h
    · exact h (reach_preserves sat hb ((flip_truth v a).mpr h))
  · intro hn
    obtain ⟨v,hv⟩ := rank_assignment f hn
    refine ⟨v,fun cl hm => ?_⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.1 hm
    simp only [clause_cons,clause_nil,or_false]
    by_cases h : v a.1 = a.2
    · exact Or.inl h
    · have edge : Reach f (flip a) b := .arc (by simp [Arc,hab])
      have x := rank_decreases edge
      have y := rank_decreases (reach_contrapositive edge)
      have truth := (hv (flip a)).mp ((flip_truth v a).mpr h)
      rw [flip_flip] at y truth
      exact Or.inr ((hv b).mpr (x.trans_lt (truth.trans_le y)))

private instance arcDecidable (f : F n) (a b : L n) : Decidable (Arc f a b) :=
  inferInstanceAs (Decidable ((flip a,b) ∈ f ∨ (b,flip a) ∈ f))

/-- Expand a reached set by all one-edge successors. -/
def expand (f : F n) (s : Finset (L n)) : Finset (L n) :=
  s ∪ Finset.univ.filter (fun y => ∃ x ∈ s, Arc f x y)

@[simp] theorem mem_expand (f : F n) (s : Finset (L n)) (y : L n) :
    y ∈ expand f s ↔ y ∈ s ∨ ∃ x ∈ s, Arc f x y := by
  simp [expand]

def explore (f : F n) (a : L n) : ℕ → Finset (L n)
  | 0 => {a}
  | k+1 => expand f (explore f a k)

theorem explore_sound (f : F n) (a : L n) (k : ℕ) {b : L n} (hb : b ∈ explore f a k) :
    Reach f a b := by
  induction k generalizing b with
  | zero =>
    have e : b = a := by simpa [explore] using hb
    subst b
    exact .refl _
  | succ k ih =>
    rw [explore,mem_expand] at hb
    rcases hb with old | ⟨mid,hm,edge⟩
    · exact ih old
    · exact .trans (ih hm) (.arc edge)

theorem explore_mono (f : F n) (a : L n) (k : ℕ) : explore f a k ⊆ explore f a (k+1) :=
  fun y h => (mem_expand f (explore f a k) y).2 (Or.inl h)

theorem explore_stable {f : F n} {a : L n} {k : ℕ}
    (h : explore f a k = explore f a (k+1)) (l : ℕ) : explore f a (k+l) = explore f a k := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change expand f (explore f a (k+l)) = _
    rw [ih]
    exact h.symm

theorem explore_closed (f : F n) (a : L n) :
    expand f (explore f a (2*n)) = explore f a (2*n) := by
  by_contra bad
  have grow (k : ℕ) (hk : k ≤ 2*n) : k+1 ≤ (explore f a k).card := by
    induction k with
    | zero => simp [explore]
    | succ k ih =>
      have e : explore f a k ≠ explore f a (k+1) := by
        intro eq
        have h1 := explore_stable eq (2*n-k)
        have h2 := explore_stable eq (2*n-k+1)
        have k1 : k+(2*n-k) = 2*n := by omega
        have k2 : k+(2*n-k+1) = 2*n+1 := by omega
        rw [k1] at h1
        rw [k2] at h2
        exact bad (h2.trans h1.symm)
      have strict : explore f a k ⊂ explore f a (k+1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨explore_mono f a k,e⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card strict))
  have g := grow (2*n) (by omega)
  have size := Finset.card_le_univ (explore f a (2*n))
  have e : Fintype.card (L n) = 2*n := by simp [L,Fintype.card_prod,Nat.mul_comm]
  rw [e] at size
  omega

theorem explore_complete (f : F n) (a b : L n) :
    b ∈ explore f a (2*n) ↔ Reach f a b := by
  refine ⟨explore_sound f a _,fun reach => ?_⟩
  let s := explore f a (2*n)
  have ha (k : ℕ) : a ∈ explore f a k := by
    induction k with
    | zero => simp [explore]
    | succ k ih => exact explore_mono f a k ih
  have preserve {x y : L n} (e : Reach f x y) : x ∈ s → y ∈ s := by
    induction e with
    | refl => exact id
    | arc e =>
      intro hx
      have hy := (mem_expand f s _).2 (Or.inr ⟨_,hx,e⟩)
      simpa only [s,explore_closed] using hy
    | trans _ _ left right => exact fun hx => right (left hx)
  exact preserve reach (ha _)

/-- Finite graph reachability tests recover the usual 2-SAT algorithm.
This implementation uses dense expansions; it is not the linear SCC implementation. -/
def solve (f : F n) : Bool :=
  (List.finRange n).all fun i =>
    !(decide ((i,false) ∈ explore f (i,true) (2*n)) &&
      decide ((i,true) ∈ explore f (i,false) (2*n)))

theorem solve_correct (f : F n) : solve f = true ↔ (Formula f).Sat := by
  rw [satisfiable_iff]
  unfold solve
  rw [List.all_eq_true]
  have ok (i : Fin n) :
      (!(decide ((i,false) ∈ explore f (i,true) (2*n)) &&
         decide ((i,true) ∈ explore f (i,false) (2*n)))) = true ↔
      ¬ (Reach f (i,true) (i,false) ∧ Reach f (i,false) (i,true)) := by
    constructor
    · intro flag both
      have ha := (explore_complete f (i,true) (i,false)).mpr both.1
      have hb := (explore_complete f (i,false) (i,true)).mpr both.2
      simp [ha,hb] at flag
    · intro no
      by_cases ha : (i,false) ∈ explore f (i,true) (2*n)
      · have hb : (i,true) ∉ explore f (i,false) (2*n) :=
          fun b => no ⟨(explore_complete _ _ _).mp ha,(explore_complete _ _ _).mp b⟩
        simp [ha,hb]
      · simp [ha]
  constructor
  · intro h a
    rcases a with ⟨i,b⟩
    have q := (ok i).mp (h i (by simp))
    cases b
    · simpa only [flip,Bool.not_false,and_comm] using q
    · exact q
  · intro h i _
    exact (ok i).mpr (h (i,true))

end CLRS.NPCompleteness.CircuitSAT.TwoSAT
