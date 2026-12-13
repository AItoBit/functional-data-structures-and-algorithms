import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum subarrays (§4.1)

A call on a nonempty `[l,h)` reads exactly the indicated zero-based range of an array
represented by an index function. The proofs apply to both integers and
reals. The algorithms use running sums, never the specification's prefix sums.
-/

namespace CLRS.Divide.Subarray
variable {R : Type*} [CommRing R]

/-- A candidate always records both endpoints as well as its sum. -/
structure Segment (R : Type*) where
  lo : ℕ
  hi : ℕ
  value : R
  deriving Repr, DecidableEq

def pref (A : ℕ → R) : ℕ → R
  | 0 => 0
  | i+1 => pref A i + A i

def weight (A : ℕ → R) (i j : ℕ) := pref A j - pref A i

theorem single (A : ℕ → R) (i : ℕ) : weight A i (i+1) = A i := by
  simp [weight, pref]

theorem split (A : ℕ → R) (i m j : ℕ) : weight A i m + weight A m j = weight A i j := by
  unfold weight
  ring

/-- Prefix sums of changes telescope. Every legal interval is exactly one trade. -/
theorem profit (p : ℕ → R) (i j : ℕ) :
    weight (fun t => p (t+1) - p t) i j = p j - p i := by
  have hp (k : ℕ) : pref (fun t => p (t+1) - p t) k = p k - p 0 := by
    induction k with
    | zero => simp [pref]
    | succ k ih => rw [pref, ih]; ring
  rw [weight, hp, hp]
  ring

def Inside (l h i j : ℕ) := l ≤ i ∧ i < j ∧ j ≤ h
def Crosses (l m h i j : ℕ) := l ≤ i ∧ i < m ∧ m < j ∧ j ≤ h
def Starts (l h i j : ℕ) := i = l ∧ i < j ∧ j ≤ h
def Ends (l h i j : ℕ) := l ≤ i ∧ i < j ∧ j = h

variable [LinearOrder R]

/-- Feasibility, honest score and domination of every feasible pair. -/
structure Wins (A : ℕ → R) (P : ℕ → ℕ → Prop) (s : Segment R) : Prop where
  feasible : P s.lo s.hi
  accurate : s.value = weight A s.lo s.hi
  optimal : ∀ i j, P i j → weight A i j ≤ s.value

abbrev Optimal (A : ℕ → R) (l h : ℕ) := Wins A (Inside l h)

/-- The earlier argument wins ties. -/
def better (x y : Segment R) := if y.value ≤ x.value then x else y

variable {A : ℕ → R} {l m h : ℕ} {x y : Segment R}

theorem Wins.combine {P Q S : ℕ → ℕ → Prop} (hx : Wins A P x) (hy : Wins A Q y)
    (cover : ∀ i j, S i j ↔ P i j ∨ Q i j) : Wins A S (better x y) := by
  unfold better
  split_ifs with h
  · refine ⟨(cover _ _).mpr (.inl hx.feasible), hx.accurate, ?_⟩
    intro i j hij
    exact ((cover _ _).mp hij).elim (hx.optimal i j) fun p => (hy.optimal i j p).trans h
  · refine ⟨(cover _ _).mpr (.inr hy.feasible), hy.accurate, ?_⟩
    intro i j hij
    exact ((cover _ _).mp hij).elim (fun p => (hx.optimal i j p).trans (not_le.mp h).le)
      (hy.optimal i j)


def unitSegment (A : ℕ → R) (l : ℕ) : Segment R := ⟨l,l+1,A l⟩

theorem unit_correct {P : ℕ → ℕ → Prop} (A : ℕ → R) (l : ℕ)
    (hc : ∀ i j, P i j ↔ i = l ∧ j = l+1) : Wins A P (unitSegment A l) := by
  refine ⟨(hc _ _).mpr ⟨rfl,rfl⟩, (single A l).symm, ?_⟩
  intro i j hij
  obtain ⟨rfl,rfl⟩ := (hc i j).mp hij
  exact (single _ _).le

/-- The scan visits indices 0 through k. It remembers the first largest
prefix and its sum, plus the total for the next update. -/
structure Scan (R : Type*) where
  idx : ℕ
  best : R
  total : R

def scan (f : ℕ → R) : ℕ → Scan R
  | 0 => let v := f 0; ⟨0, v, v⟩
  | k+1 =>
    let s := scan f k
    let v := s.total + f (k+1)
    if s.best < v then ⟨k+1, v, v⟩ else ⟨s.idx, s.best, v⟩

theorem scan_correct (f p : ℕ → R) (k : ℕ) (hz : p 0 = f 0)
    (hs : ∀ i < k, p (i+1) = p i + f (i+1)) :
    let s := scan f k
    s.total = p k ∧ s.idx ≤ k ∧ s.best = p s.idx ∧ ∀ i ≤ k, p i ≤ s.best := by
  induction k with
  | zero =>
    simp [scan, hz]
  | succ k ih =>
    obtain ⟨ht,hi,hb,hm⟩ := ih (fun i h => hs i (by omega))
    rw [scan]
    dsimp only
    rw [ht, ← hs k (by omega)]
    split_ifs with h
    · refine ⟨rfl,le_rfl,rfl,fun i h' => ?_⟩
      rcases h'.eq_or_lt with rfl | hl
      · exact le_rfl
      · exact (hm i (by omega)).trans h.le
    · refine ⟨rfl,hi.trans (by omega),hb,fun i h' => ?_⟩
      rcases h'.eq_or_lt with rfl | hl
      · exact not_lt.mp h
      · exact hm i (by omega)

def bestStart (A : ℕ → R) (l h : ℕ) : Segment R :=
  let s := scan (fun i => A (l+i)) (h-l-1)
  ⟨l, l+s.idx+1, s.best⟩

def bestEnd (A : ℕ → R) (l h : ℕ) : Segment R :=
  let s := scan (fun i => A (h-1-i)) (h-l-1)
  ⟨h-1-s.idx, h, s.best⟩

theorem bestStart_correct (A : ℕ → R) (hl : l < h) :
    Wins A (Starts l h) (bestStart A l h) := by
  have hs : ∀ i < h-l-1, weight A l (l+(i+1)+1) = weight A l (l+i+1) + A (l+(i+1)) := by
    intro i _
    rw [Nat.add_assoc l i 1, weight, weight, pref]
    ring
  obtain ⟨_,hi,hb,hm⟩ := scan_correct (fun i => A (l+i)) (fun i => weight A l (l+i+1))
    (h-l-1) (by simpa using single A l) hs
  unfold bestStart
  dsimp only
  refine ⟨by unfold Starts; dsimp; omega,hb,?_⟩
  rintro i j ⟨rfl,hij,hjh⟩
  simpa only [show i+(j-i-1)+1 = j by omega] using hm (j-i-1) (by omega)

theorem bestEnd_correct (A : ℕ → R) (hl : l < h) :
    Wins A (Ends l h) (bestEnd A l h) := by
  have hz : weight A (h-1-0) h = A (h-1-0) := by
    simpa only [Nat.sub_zero, show h-1+1 = h by omega] using single A (h-1)
  have hs : ∀ i < h-l-1, weight A (h-1-(i+1)) h =
      weight A (h-1-i) h + A (h-1-(i+1)) := by
    intro i hi
    have e := split A (h-1-(i+1)) (h-1-(i+1)+1) h
    rw [single, show h-1-(i+1)+1 = h-1-i by omega, add_comm] at e
    exact e.symm
  obtain ⟨_,hi,hb,hm⟩ := scan_correct (fun i => A (h-1-i)) (fun i => weight A (h-1-i) h)
    (h-l-1) hz hs
  unfold bestEnd
  dsimp only
  refine ⟨by unfold Ends; dsimp; omega,hb,?_⟩
  rintro i j ⟨hli,hij,rfl⟩
  simpa only [show j-1-(j-1-i) = i by omega] using hm (j-1-i) (by omega)

/-- FIND-MAX-CROSSING-SUBARRAY. Both component intervals are nonempty. -/
def crossing (A : ℕ → R) (l m h : ℕ) : Segment R :=
  let x := bestEnd A l m
  let y := bestStart A m h
  ⟨x.lo, y.hi, x.value + y.value⟩

variable [IsStrictOrderedRing R]

theorem crossing_correct (A : ℕ → R) (hl : l < m) (hr : m < h) :
    Wins A (Crosses l m h) (crossing A l m h) := by
  have p := bestEnd_correct A hl
  have q := bestStart_correct A hr
  obtain ⟨il,ij,je⟩ := p.feasible
  obtain ⟨ie,jk,kh⟩ := q.feasible
  unfold crossing
  dsimp only
  refine ⟨⟨il, je ▸ ij, ie ▸ jk, kh⟩, ?_, ?_⟩
  · rw [p.accurate, q.accurate, je, ie, split]
  · rintro i j ⟨hil,him,hmj,hjh⟩
    rw [← split A i m j]
    exact add_le_add (p.optimal i m ⟨hil,him,rfl⟩) (q.optimal m j ⟨rfl,hmj,hjh⟩)

/-- Exercise 4.1-2. Scan all possible right ends for each fixed left end.
Each new combination requires just one extra entry in the running sum. -/
def brute (A : ℕ → R) (l h : ℕ) : Segment R :=
  if h ≤ l+1 then unitSegment A l
  else better (bestStart A l h) (brute A (l+1) h)
termination_by h-l
decreasing_by omega

omit [IsStrictOrderedRing R] in
theorem brute_correct (A : ℕ → R) (hl : l < h) : Optimal A l h (brute A l h) := by
  induction hn : h-l using Nat.strong_induction_on generalizing l h with
  | h n ih =>
    rw [brute]
    split_ifs with hs
    · exact unit_correct A l fun i j => by unfold Inside; omega
    · exact (bestStart_correct A hl).combine
        (ih (h-(l+1)) (by omega) (l := l+1) (h := h) (by omega) rfl)
        fun i j => by unfold Starts Inside; omega

/-- Left half receives the extra element for an odd length. -/
def mid (l h : ℕ) := (l+h+1)/2

theorem interior (hs : l+1 < h) : l < mid l h ∧ mid l h < h := by
  unfold mid
  omega

/-- Figure 4.4. The three classes of intervals are disjoint and exhaustive. -/
theorem classify (hl : l < m) (hr : m < h) (i j : ℕ) :
    (Inside l h i j ↔ (Inside l m i j ∨ Inside m h i j) ∨ Crosses l m h i j) ∧
    ¬ (Inside l m i j ∧ Inside m h i j) ∧
    ¬ ((Inside l m i j ∨ Inside m h i j) ∧ Crosses l m h i j) := by
  unfold Inside Crosses
  omega

/-- FIND-MAXIMUM-SUBARRAY with the optional Exercise 4.1-3 cutoff.
Tests the left answer, then the right, then the crossing one, breaking
ties in that order. Cutoff 0 is the unmodified algorithm. -/
def solve (cutoff : ℕ) (A : ℕ → R) (l h : ℕ) : Segment R :=
  if h ≤ l+1 then unitSegment A l
  else if h-l < cutoff then brute A l h
  else
    let m := mid l h
    let u := solve cutoff A l m
    let v := solve cutoff A m h
    better (better u v) (crossing A l m h)
termination_by h-l
decreasing_by all_goals unfold mid; omega

theorem solve_correct (cutoff : ℕ) (A : ℕ → R) (hl : l < h) :
    Optimal A l h (solve cutoff A l h) := by
  induction hn : h-l using Nat.strong_induction_on generalizing l h with
  | h n ih =>
    rw [solve]
    split_ifs with hs hc
    · exact unit_correct A l fun i j => by unfold Inside; omega
    · exact brute_correct A hl
    · have ⟨hlm,hmh⟩ := interior (not_le.mp hs)
      have left := ih _ (show mid l h-l < n by omega) hlm rfl
      have right := ih _ (show h-mid l h < n by omega) hmh rfl
      have both := left.combine (S := fun i j => Inside l (mid l h) i j ∨ Inside (mid l h) h i j)
        right (fun _ _ => Iff.rfl)
      exact both.combine (crossing_correct A hlm hmh) fun i j => (classify hlm hmh i j).1

/-- Trade dates are the two end points of the optimal interval of changes. -/
theorem optimal_trade (p : ℕ → R) (n : ℕ) (hn : 0 < n) :
    let s := solve 0 (fun i => p (i+1) - p i) 0 n
    s.lo < s.hi ∧ s.hi ≤ n ∧ s.value = p s.hi - p s.lo ∧
      ∀ i j, i < j → j ≤ n → p j - p i ≤ s.value := by
  have H := solve_correct 0 (fun i => p (i+1) - p i) hn
  exact ⟨H.feasible.2.1, H.feasible.2.2, H.accurate.trans (profit p _ _),
    fun i j hi hj => (profit p i j) ▸ H.optimal i j ⟨Nat.zero_le _,hi,hj⟩⟩

/-- Exercise 4.1-1. With strictly negative entries any maximizing segment
consists of one largest entry. -/
theorem all_negative (hs : Optimal A l h x) (neg : ∀ i, l ≤ i → i < h → A i < 0) :
    x.hi = x.lo+1 ∧ x.value = A x.lo ∧ ∀ i, l ≤ i → i < h → A i ≤ x.value := by
  obtain ⟨hl,hi,hh⟩ := hs.feasible
  have eq : x.hi = x.lo+1 := by
    by_contra he
    have le := hs.optimal x.lo (x.hi-1) ⟨hl, by omega, by omega⟩
    have a := neg (x.hi-1) (by omega) (by omega)
    have b := split A x.lo (x.hi-1) (x.hi-1+1)
    rw [single, show x.hi-1+1 = x.hi by omega, ← hs.accurate] at b
    linarith
  refine ⟨eq, by rw [hs.accurate, eq, single], ?_⟩
  intro i hi hj
  rw [← single A i]
  exact hs.optimal i (i+1) ⟨hi,by omega,by omega⟩

/-- Exercise 4.1-1, including the recursive algorithm's left-first tie rule. -/
theorem first_largest (hl : l < h) (neg : ∀ i, l ≤ i → i < h → A i < 0) :
    ∀ i, l ≤ i → i < (solve 0 A l h).lo → A i < (solve 0 A l h).value := by
  induction hn : h-l using Nat.strong_induction_on generalizing l h with
  | h n ih =>
    have e := (all_negative (solve_correct 0 A hl) neg).1
    rw [solve, if_neg (Nat.not_lt_zero _)] at e ⊢
    split_ifs at e ⊢ with hs
    · simp [unitSegment]; intro i hi hj; omega
    · have ⟨hlm,hmh⟩ := interior (not_le.mp hs)
      have left := ih _ (show mid l h-l < n by omega) hlm
        (fun i a b => neg i a (b.trans hmh)) rfl
      have right := ih _ (show h-mid l h < n by omega) hmh
        (fun i a b => neg i (hlm.le.trans a) b) rfl
      have hc := (crossing_correct A hlm hmh).feasible
      unfold Crosses at hc
      unfold better at e ⊢
      dsimp only at e ⊢
      split_ifs at e ⊢ with hr ht
      · exact left
      · omega
      · intro i hi hj
        by_cases hil : i < mid l h
        · have hs := (solve_correct 0 A hlm).optimal i (i+1) ⟨hi,by omega,by omega⟩
          rw [single] at hs
          exact hs.trans_lt (not_le.mp hr)
        · exact right i (by omega) hj
      · omega

/-- With nonnegative entries the entire interval attains the greatest sum. -/
theorem all_nonnegative (A : ℕ → R) (hl : l < h)
    (nn : ∀ i, l ≤ i → i < h → 0 ≤ A i) :
    Optimal A l h ⟨l,h,weight A l h⟩ := by
  have mono : ∀ i j, l ≤ i → i ≤ j → j ≤ h → pref A i ≤ pref A j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro h'
      rw [pref]
      exact (ih (by omega)).trans (le_add_of_nonneg_right (nn j (by omega) (by omega)))
  refine ⟨⟨le_rfl,hl,le_rfl⟩,rfl,?_⟩
  rintro i j ⟨hli,hij,hjh⟩
  exact sub_le_sub (mono j h (by omega) hjh le_rfl) (mono l i le_rfl hli (by omega))

/-- Exercise 4.1-4. Add the option of the empty interval. -/
def withEmpty (l : ℕ) (x : Segment R) := better x ⟨l,l,0⟩

omit [IsStrictOrderedRing R] in
theorem withEmpty_correct (hs : Optimal A l h x) :
    Wins A (fun i j => l ≤ i ∧ i ≤ j ∧ j ≤ h) (withEmpty l x) := by
  have hl := hs.feasible
  unfold Inside at hl
  have he : Wins A (fun i j => l ≤ i ∧ i = j ∧ j ≤ h) ⟨l,l,0⟩ := by
    refine ⟨⟨le_rfl,rfl,by dsimp; omega⟩,by simp [weight],?_⟩
    rintro i j ⟨_,rfl,_⟩
    simp [weight]
  exact hs.combine he fun i j => by unfold Inside; omega

/-! ## Exercise 4.1-5. A single forward pass -/

def extend (x : Segment R) (z : R) : Segment R := ⟨x.lo, x.hi+1, x.value+z⟩

/-- Extending a best suffix yields the best suffix of length at least two. -/
theorem extend_correct (hs : Wins A (Ends l h) x) :
    Wins A (fun i j => l ≤ i ∧ i < h ∧ j = h+1) (extend x (A h)) := by
  obtain ⟨hl,hh,he⟩ := hs.feasible
  unfold extend
  refine ⟨⟨hl,he ▸ hh,by simp [he]⟩,?_,?_⟩
  · rw [hs.accurate, he, ← single A h, split]
  · rintro i j ⟨hli,hih,rfl⟩
    rw [← split A i h (h+1), single]
    exact add_le_add_right (hs.optimal i h ⟨hli,hih,rfl⟩) _

/-- The state consists of the best suffix and the best interval seen so far.
Each update reads one new element and makes two comparisons. -/
def update (A : ℕ → R) (h : ℕ) (s : Segment R × Segment R) : Segment R × Segment R :=
  let v := A h
  let e := better (extend s.1 v) ⟨h,h+1,v⟩
  (e, better s.2 e)

theorem update_correct (hx : Wins A (Ends l h) x) (hy : Optimal A l h y) :
    let s := update A h (x,y)
    Wins A (Ends l (h+1)) s.1 ∧ Optimal A l (h+1) s.2 := by
  have hh := hx.feasible
  unfold Ends at hh
  have u := unit_correct (P := fun i j => i = h ∧ j = h+1) A h fun _ _ => Iff.rfl
  have e := (extend_correct hx).combine (S := Ends l (h+1)) u fun i j => by unfold Ends; omega
  exact ⟨e, hy.combine e fun i j => by unfold Ends Inside; omega⟩

/-- After initializing from entry l, perform k more constant-size updates. -/
def forward (A : ℕ → R) (l k : ℕ) : Segment R × Segment R :=
  let first := unitSegment A l
  Nat.fold k (fun i _ => update A (l+i+1)) (first,first)

theorem forward_correct (A : ℕ → R) (l k : ℕ) :
    Wins A (Ends l (l+k+1)) (forward A l k).1 ∧ Optimal A l (l+k+1) (forward A l k).2 := by
  induction k with
  | zero =>
    simp only [forward, Nat.fold_zero, Nat.add_zero]
    exact ⟨unit_correct A l fun i j => by unfold Ends; omega,
      unit_correct A l fun i j => by unfold Inside; omega⟩
  | succ k ih =>
    rw [show forward A l (k+1) = update A (l+k+1) (forward A l k) by
      unfold forward; dsimp only; rw [Nat.fold_succ]]
    exact update_correct ih.1 ih.2

def linear (A : ℕ → R) (l h : ℕ) := (forward A l (h-l-1)).2

theorem linear_correct (A : ℕ → R) (hl : l < h) : Optimal A l h (linear A l h) := by
  simpa only [linear, show l + (h-l-1) + 1 = h by omega] using (forward_correct A l (h-l-1)).2

omit [IsStrictOrderedRing R] in
theorem agree (hx : Optimal A l h x) (hy : Optimal A l h y) : x.value = y.value :=
  le_antisymm (hx.accurate.trans_le (hy.optimal _ _ hx.feasible))
    (hy.accurate.trans_le (hx.optimal _ _ hy.feasible))

/-- Equal scores are guaranteed, even though equally good intervals can differ. -/
theorem implementations_agree (A : ℕ → R) (hl : l < h) (cutoff : ℕ) :
    (brute A l h).value = (solve cutoff A l h).value ∧
    (solve cutoff A l h).value = (linear A l h).value :=
  ⟨agree (brute_correct A hl) (solve_correct cutoff A hl),
   agree (solve_correct cutoff A hl) (linear_correct A hl)⟩

/-! ## Worked examples -/

def prices : Array ℤ := #[100,113,110,85,105,102,86,63,81,101,94,106,101,79,94,90,97]
def changes (p : Array ℤ) (i : ℕ) := p.getD (i+1) 0 - p.getD i 0

/-- Figures 4.1 and 4.3. Days 8–11 of changes are the interval [7,11). -/
theorem stock_example :
    solve 0 (changes prices) 0 16 = ⟨7,11,43⟩ ∧
    brute (changes prices) 0 16 = ⟨7,11,43⟩ ∧
    linear (changes prices) 0 16 = ⟨7,11,43⟩ := by
  simp (config := {decide := true}) only [solve, brute, mid, ↓reduceIte]

/-- Figure 4.2. The profitable trade need not use either global extreme. -/
theorem extrema_counterexample :
    let p : Array ℤ := #[10,11,7,10,6]
    solve 0 (changes p) 0 4 = ⟨2,3,3⟩ ∧ p[4]! < p[2]! ∧ p[3]! < p[1]! := by
  simp (config := {decide := true}) only [solve, brute, mid, ↓reduceIte]

/-- For Figure 4.2 all other legal trades make strictly less profit. -/
theorem extrema_unique :
    let p : Array ℤ := #[10,11,7,10,6]
    ∀ i j : Fin 5, i < j → (i.val ≠ 2 ∨ j.val ≠ 3) → p[j.val]! - p[i.val]! < 3 := by
  decide +kernel

end CLRS.Divide.Subarray
