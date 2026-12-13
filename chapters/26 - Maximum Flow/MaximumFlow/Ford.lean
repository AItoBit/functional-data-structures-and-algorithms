import MaximumFlow.Augment
import MaximumFlow.FordSearch
import Mathlib.Algebra.Order.Ring.Int

namespace CLRS.MaximumFlow.Ford

/-- Compute a minimum over an existing entry and a list of additional entries. -/
def minimumWith [Min R] (f : A → R) (first : R) : List A → R
  | [] => first
  | a::xs => min (f a) (minimumWith f first xs)

theorem minimumWith_le_first [LinearOrder R] (f : A → R) (first : R) (xs : List A) :
    minimumWith f first xs ≤ first := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact (min_le_right _ _).trans ih

theorem minimumWith_le_mem [LinearOrder R] (f : A → R) (first : R) {xs : List A} {a : A}
    (mem : a ∈ xs) : minimumWith f first xs ≤ f a := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem minimumWith_positive [LinearOrder R] [Zero R] (f : A → R) {first : R}
    {xs : List A} (firstPos : 0 < first) (positive : ∀ a ∈ xs, 0 < f a) :
    0 < minimumWith f first xs := by
  induction xs with
  | nil => exact firstPos
  | cons a xs ih =>
    exact lt_min (positive _ List.mem_cons_self)
      (ih fun b h => positive b (List.mem_cons_of_mem _ h))

section Ordered
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

def positiveResidual (c f : Matrix (Fin n) R) (u v : Fin n) : Bool :=
  decide (0 < residual c f u v)

def bottleneck (c f : Matrix (Fin n) R) (s v : Fin n) (xs : List (Fin n)) : R :=
  minimumWith (fun p => residual c f p.1 p.2) (residual c f s v) (pathArcs v xs)

def augmentAlong (c f : Matrix (Fin n) R) (s : Fin n) :
    List (Fin n) → Option (Matrix (Fin n) R)
  | [] => none
  | v::xs => some (augment c f (bottleneck c f s v xs) (pathArcs s (v::xs)))

theorem augmentAlong_correct {c f : Matrix (Fin n) R} {s t : Fin n} {xs : List (Fin n)}
    (ne : s ≠ t) (h : Feasible c f s t)
    (ending : pathEnd s xs = t) (simple : (s::xs).Nodup)
    (positive : ∀ u v, (u,v) ∈ pathArcs s xs → 0 < residual c f u v) :
    ∃ g, augmentAlong c f s xs = some g ∧ Feasible c g s t ∧ value f s < value g s := by
  cases xs with
  | nil => exact (ne ending).elim
  | cons v xs =>
    have pos : 0 < bottleneck c f s v xs :=
      minimumWith_positive _ (positive _ _ List.mem_cons_self)
        (fun p hp => positive p.1 p.2 (List.mem_cons_of_mem _ hp))
    have cap (u w : Fin n) (arc : (u,w) ∈ pathArcs s (v::xs)) :
        bottleneck c f s v xs ≤ residual c f u w := by
      rcases List.mem_cons.mp arc with e | e
      · cases e
        exact minimumWith_le_first _ _ _
      · exact minimumWith_le_mem _ _ e
    obtain ⟨feas, val⟩ := augment_correct ne h ending simple pos.le cap
    exact ⟨_,rfl,feas,val ▸ lt_add_of_pos_right _ pos⟩

def step (c : Matrix (Fin n) R) (s t : Fin n) (f : Matrix (Fin n) R) :
    Option (Matrix (Fin n) R) :=
  (findPath (positiveResidual c f) s t).bind (augmentAlong c f s)

theorem step_some {c f g : Matrix (Fin n) R} {s t : Fin n}
    (ne : s ≠ t) (h : Feasible c f s t) (found : step c s t f = some g) :
    Feasible c g s t ∧ value f s < value g s := by
  cases e : findPath (positiveResidual c f) s t with
  | none => simp [step,e] at found
  | some xs =>
    obtain ⟨ending,nd,_,good⟩ := search_sound e
    obtain ⟨g',found',feas,lt⟩ := augmentAlong_correct ne h ending nd
      (fun a b edge => of_decide_eq_true (good _ _ edge))
    simp [step,e,found'] at found
    subst g
    exact ⟨feas,lt⟩

omit [IsOrderedAddMonoid R] in
theorem step_none_iff {c f : Matrix (Fin n) R} {s t : Fin n} (ne : s ≠ t) :
    step c s t f = none ↔ ¬ ResidualReach (fun u v => 0 < residual c f u v) s t := by
  have pred : (fun u v => positiveResidual c f u v = true) =
      fun u v => 0 < residual c f u v := by
    funext u v
    simp [positiveResidual]
  rw [← pred, ← findPath_none_iff]
  cases e : findPath (positiveResidual c f) s t with
  | none => simp [step,e]
  | some xs =>
    obtain ⟨ending,_,_,_⟩ := search_sound e
    cases xs with
    | nil => exact (ne ending).elim
    | cons v xs => simp [step,e,augmentAlong]

theorem step_none_maximum {c f : Matrix (Fin n) R} {s t : Fin n}
    (ne : s ≠ t) (h : Feasible c f s t) (blocked : step c s t f = none) :
    Maximum c f s t := by
  obtain ⟨_,_,_,_,maximum,_⟩ := residual_cut h ((step_none_iff ne).mp blocked)
  exact maximum

def runFuel (c : Matrix (Fin n) R) (s t : Fin n) :
    ℕ → Matrix (Fin n) R → Matrix (Fin n) R
  | 0, f => f
  | k+1, f => match step c s t f with
    | none => f
    | some g => runFuel c s t k g

end Ordered

/-- Each positive integer augmentation increases the value by at least
one. The initial gap to the singleton source cut is enough fuel. -/
theorem runFuel_blocked {c : Matrix (Fin n) ℤ} {s t : Fin n} (ne : s ≠ t)
    (fuel : ℕ) {f : Matrix (Fin n) ℤ} (h : Feasible c f s t)
    (gap : cutCapacity c {s} - value f s ≤ (fuel : ℤ)) :
    Feasible c (runFuel c s t fuel f) s t ∧ step c s t (runFuel c s t fuel f) = none := by
  induction fuel generalizing f with
  | zero =>
    change Feasible c f s t ∧ step c s t f = none
    refine ⟨h,?_⟩
    cases e : step c s t f with
    | none => rfl
    | some g =>
      obtain ⟨valid,lt⟩ := step_some ne h e
      have upper := weak_duality valid (S:={s}) (by simp) (by simp [Ne.symm ne])
      omega
  | succ k ih =>
    cases e : step c s t f with
    | none => simpa [runFuel,e] using h
    | some g =>
      obtain ⟨valid,lt⟩ := step_some ne h e
      exact show Feasible c (runFuel c s t (k+1) f) s t ∧
          step c s t (runFuel c s t (k+1) f) = none from
        by simpa [runFuel,e] using ih valid (by omega)

/-- Integer Ford–Fulkerson from the zero flow. -/
def run (c : Matrix (Fin n) ℤ) (s t : Fin n) : Matrix (Fin n) ℤ :=
  runFuel c s t (cutCapacity c {s}).toNat (fun _ _ => 0)

/-- Integer Ford–Fulkerson terminates at a maximum flow and a matching
minimum-cut certificate. -/
theorem run_maximum (c : Matrix (Fin n) ℤ) (s t : Fin n)
    (ne : s ≠ t) (hn : ∀ u v, 0 ≤ c u v) :
    ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧ value (run c s t) s = cutCapacity c S ∧
      Maximum c (run c s t) s t ∧
      ∀ T : Finset (Fin n), s ∈ T → t ∉ T → cutCapacity c S ≤ cutCapacity c T := by
  have h := zero_feasible hn s t
  have up := weak_duality h (S:={s}) (by simp) (by simp [Ne.symm ne])
  have zero : value (fun _ _ : Fin n => (0:ℤ)) s = 0 := by simp [value,net]
  rw [zero] at up
  have eq := Int.toNat_of_nonneg up
  obtain ⟨valid,block⟩ := runFuel_blocked ne (cutCapacity c {s}).toNat h (by omega)
  exact residual_cut valid ((step_none_iff ne).mp block)

end CLRS.MaximumFlow.Ford
