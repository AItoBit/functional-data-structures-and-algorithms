import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Abel

/-!
Chapter 25.3. Reweighting is stated for arbitrary ordered additive
commutative groups. A relation permits parallel directed arcs.
-/
namespace CLRS.AllPairs.Johnson

abbrev Graph (V W : Type*) := V → V → W → Prop

inductive Walk [AddMonoid W] (g : Graph V W) (s : V) : V → W → ℕ → Prop
  | start : Walk g s s 0 0
  | step : Walk g s u d k → g u v c → Walk g s v (d+c) (k+1)

def Minimum [AddMonoid W] [LE W] (g : Graph V W) (s t : V) (d : W) : Prop :=
  (∃ k, Walk g s t d k) ∧ ∀ c k, Walk g s t c k → d ≤ c

def Exact [AddMonoid W] [LE W] (g : Graph V W) (s t : V) : Option W → Prop
  | none => ¬∃ c k, Walk g s t c k
  | some d => Minimum g s t d

def reweight [AddCommGroup W] (g : Graph V W) (h : V → W) : Graph V W :=
  fun u v d => ∃ c, g u v c ∧ d = c+h u-h v

def Feasible [AddMonoid W] [LE W] (g : Graph V W) (h : V → W) : Prop :=
  ∀ u v c, g u v c → h v ≤ h u + c

def Nonnegative [Zero W] [LE W] (g : Graph V W) : Prop :=
  ∀ u v c, g u v c → 0 ≤ c

theorem walk_reweight [AddCommGroup W] {g : Graph V W} {s t : V} {d : W} {k : ℕ}
    (h : V → W) (p : Walk g s t d k) :
    Walk (reweight g h) s t (d+h s-h t) k := by
  induction p with
  | start => simpa using Walk.start (g := reweight g h) (s := s)
  | @step u d k v c p e ih =>
    have step := Walk.step ih (show reweight g h u v (c+h u-h v) from ⟨c,e,rfl⟩)
    convert step using 1; abel

theorem walk_unweight [AddCommGroup W] {g : Graph V W} {s t : V} {d : W} {k : ℕ}
    (h : V → W) (p : Walk (reweight g h) s t d k) :
    Walk g s t (d+h t-h s) k := by
  induction p with
  | start => simpa using Walk.start (g := g) (s := s)
  | @step u d k v c p e ih =>
    obtain ⟨a,edge,rfl⟩ := e
    convert Walk.step ih edge using 1; abel

theorem walk_reweight_iff [AddCommGroup W] {g : Graph V W} {s t : V} {d : W} {k : ℕ}
    (h : V → W) :
    Walk (reweight g h) s t (d+h s-h t) k ↔ Walk g s t d k := by
  refine ⟨fun p => ?_, walk_reweight h⟩
  have q := walk_unweight h p
  convert q using 1; abel

theorem cycle_weight_preserved [AddCommGroup W] {g : Graph V W} {s : V} {d : W} {k : ℕ}
    (h : V → W) : Walk (reweight g h) s s d k ↔ Walk g s s d k := by
  simpa using (walk_reweight_iff (g := g) (s := s) (t := s) (d := d) (k := k) h)

section Ordered
variable [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

theorem minimum_reweight_iff {g : Graph V W} {s t : V} {d : W} (h : V → W) :
    Minimum (reweight g h) s t (d+h s-h t) ↔ Minimum g s t d := by
  constructor
  · intro ⟨⟨k,att⟩,le⟩
    refine ⟨⟨k,(walk_reweight_iff h).1 att⟩,fun c k p => ?_⟩
    have q := le _ _ (walk_reweight h p)
    exact le_of_add_le_add_right ((sub_le_sub_iff_right _).1 q)
  · intro ⟨⟨k,att⟩,le⟩
    refine ⟨⟨k,walk_reweight h att⟩,fun c k p => ?_⟩
    have q := le _ _ (walk_unweight h p)
    have r := sub_le_sub_right (add_le_add_right q (h s)) (h t)
    convert r using 1; abel

theorem exact_unweight {g : Graph V W} {s t : V} {d : Option W} (h : V → W)
    (ex : Exact (reweight g h) s t d) : Exact g s t (d.map fun x => x+h t-h s) := by
  cases d with
  | none =>
    intro ⟨c,k,p⟩
    exact ex ⟨_,_,walk_reweight h p⟩
  | some d =>
    have q := (minimum_reweight_iff (g := g) (s := s) (t := t) (d := d+h t-h s) h).1
    have eq : d+h t-h s+h s-h t = d := by abel
    rw [eq] at q
    exact q ex

theorem feasible_iff_nonnegative (g : Graph V W) (h : V → W) :
    Feasible g h ↔ Nonnegative (reweight g h) := by
  constructor
  · intro f u v d
    rintro ⟨c,e,rfl⟩
    exact sub_nonneg.mpr (by simpa [add_comm] using f u v c e)
  · intro f u v c e
    have q := f u v _ ⟨c,e,rfl⟩
    simpa [add_comm] using sub_nonneg.mp q

theorem nonnegative_walk {g : Graph V W} (nonneg : Nonnegative g)
    {s t : V} {d : W} {k : ℕ} (p : Walk g s t d k) : 0 ≤ d := by
  induction p with
  | start => exact le_rfl
  | step _ e ih => exact add_nonneg ih (nonneg _ _ _ e)

/-- Exercise 25.3-5: a nonnegative graph's zero-weight walk traverses
only zero-weight arcs. This inductive certificate records that fact for
each edge in the supplied walk, including repeated edges. -/
inductive ZeroWalk (g : Graph V W) (s : V) : V → ℕ → Prop
  | start : ZeroWalk g s s 0
  | step : ZeroWalk g s u k → g u v 0 → ZeroWalk g s v (k+1)

theorem zero_walk {g : Graph V W} (nonneg : Nonnegative g)
    {s t : V} {d : W} {k : ℕ} (p : Walk g s t d k) (zero : d = 0) : ZeroWalk g s t k := by
  induction p with
  | start => exact .start
  | @step u d k v c prev edge ih =>
    have hd := nonnegative_walk nonneg prev
    have hc := nonneg u v c edge
    have z₁ : d = 0 := le_antisymm (zero ▸ le_add_of_nonneg_right hc) hd
    have z₂ : c = 0 := le_antisymm (zero ▸ le_add_of_nonneg_left hd) hc
    exact .step (ih z₁) (z₂ ▸ edge)

theorem zero_cycle_arcs {g : Graph V W} {s : V} {k : ℕ} {h : V → W}
    (f : Feasible g h) (p : Walk g s s 0 k) : ZeroWalk (reweight g h) s s k := by
  exact zero_walk ((feasible_iff_nonnegative g h).1 f) ((cycle_weight_preserved h).2 p) rfl

omit [IsOrderedAddMonoid W] in
theorem minimum_triangle {g : Graph V W} {s u v : V} {d₁ d₂ c : W}
    (pu : Minimum g s u d₁) (pv : Minimum g s v d₂) (e : g u v c) : d₂ ≤ d₁+c := by
  obtain ⟨k,p⟩ := pu.1
  exact pv.2 _ _ (.step p e)

omit [IsOrderedAddMonoid W] in
theorem shortest_labels_feasible {g : Graph V W} {s : V} {h : V → W}
    (minima : ∀ v, Minimum g s v (h v)) : Feasible g h :=
  fun u v _ e => minimum_triangle (minima u) (minima v) e

end Ordered

/-- Adding the source supplies a zero-weight edge to every old vertex and
introduces no edge entering the new vertex. -/
def augmented [Zero W] (g : Graph V W) : Graph (Option V) W
  | none, some _, d => d = 0
  | some u, some v, d => g u v d
  | _, _, _ => False

theorem augmented_reaches [AddMonoid W] (g : Graph V W) (v : V) :
    Walk (augmented g) none (some v) 0 1 := by
  simpa using Walk.step (Walk.start (g := augmented g) (s := none))
    (show augmented g none (some v) 0 from rfl)

theorem augmented_old_walk [AddMonoid W] (g : Graph V W) {a b : V} {c : W} {k : ℕ}
    (p : Walk g a b c k) : Walk (augmented g) (some a) (some b) c k := by
  induction p with
  | start => exact .start
  | step p e ih => exact .step ih e

theorem augmented_old_walk_back [AddMonoid W] (g : Graph V W) {s : V}
    {t : Option V} {c : W} {k : ℕ} (p : Walk (augmented g) (some s) t c k) :
    ∃ v, t = some v ∧ Walk g s v c k := by
  induction p with
  | start => exact ⟨s,rfl,.start⟩
  | @step u d k v c p e ih =>
    obtain ⟨u,rfl,trail⟩ := ih
    cases v with
    | none => exact (show False from e).elim
    | some v => exact ⟨v,rfl,.step trail (show g u v c from e)⟩

theorem augmentation_feasible [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    {g : Graph V W} {h : V → W} (minima : ∀ v, Minimum (augmented g) none (some v) (h v)) :
    Feasible g h :=
  fun u v _ e => minimum_triangle (minima u) (minima v) (show augmented g (some u) (some v) _ from e)

theorem augmentation_zero_potentials [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    {g : Graph V W} (nonneg : Nonnegative g) (v : V) : Minimum (augmented g) none (some v) 0 := by
  refine ⟨⟨1,augmented_reaches g v⟩,fun d k p => nonnegative_walk ?_ p⟩
  rintro (a|a) (b|b) d e
  · exact (show False from e).elim
  · exact (show d = 0 from e).symm.le
  · exact (show False from e).elim
  · exact nonneg a b d (show g a b d from e)

end CLRS.AllPairs.Johnson
