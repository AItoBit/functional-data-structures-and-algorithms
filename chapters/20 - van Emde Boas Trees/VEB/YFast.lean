import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace CLRS.VEB.YFast

/-- Search a monotone boolean interval for the first false position.
The second component counts predicate probes. -/
def boundary (p : ℕ → Bool) (start n : ℕ) : ℕ × ℕ :=
  if h : n = 0 then (start,0)
  else
    let m := n / 2
    if p (start+m) then
      let out := boundary p (start+m+1) (n-m-1)
      (out.1, out.2+1)
    else
      let out := boundary p start m
      (out.1, out.2+1)
termination_by n
decreasing_by all_goals omega

def IsBoundary (p : ℕ → Bool) (start n k : ℕ) : Prop :=
  start ≤ k ∧ k ≤ start+n ∧
  (∀ i, start ≤ i → i < k → p i = true) ∧
  (∀ i, k ≤ i → i < start+n → p i = false)

theorem boundary_spec (p : ℕ → Bool) (mono : ∀ i j, i ≤ j → p j = true → p i = true)
    (start n : ℕ) : IsBoundary p start n (boundary p start n).1 := by
  by_cases z : n = 0
  · subst n
    simp [boundary,IsBoundary]
    exact ⟨fun _ h h' => (by omega : False).elim, fun _ h h' => (by omega : False).elim⟩
  · rw [boundary, dif_neg z]
    cases e : p (start+n/2) with
    | true =>
      simp only [e, if_true]
      let m := n/2
      let out := (boundary p (start+m+1) (n-m-1)).1
      have ⟨hl,hu,ht,hf⟩ := boundary_spec p mono (start+m+1) (n-m-1)
      change start+m+1 ≤ out at hl
      change out ≤ start+m+1+(n-m-1) at hu
      change IsBoundary p start n out
      refine ⟨by omega,by omega,?_,?_⟩
      · intro i hi hj
        by_cases h : i ≤ start+m
        · exact mono i _ h e
        · exact ht i (by omega) hj
      · intro i hi hj
        apply hf i hi
        omega
    | false =>
      simp only [e, Bool.false_eq_true, if_false]
      let m := n/2
      let out := (boundary p start m).1
      have ⟨hl,hu,ht,hf⟩ := boundary_spec p mono start m
      change out ≤ start+m at hu
      change IsBoundary p start n out
      refine ⟨hl,by omega,ht,?_⟩
      intro i hi hj
      by_cases h : i < start+m
      · exact hf i hi h
      · cases q : p i with
        | false => rfl
        | true =>
          have := mono (start+m) i (by omega) q
          simp [m,e] at this
termination_by n
decreasing_by all_goals omega

theorem boundary_probes (p : ℕ → Bool) (start n : ℕ) :
    (boundary p start n).2 ≤ Nat.log 2 n + 1 := by
  by_cases hz : n = 0
  · subst n
    simp [boundary]
  · rw [boundary, dif_neg hz]
    cases e : p (start+n/2) with
    | true =>
      simp only [e,if_true]
      let m := n/2
      have le := boundary_probes p (start+m+1) (n-m-1)
      have half : n-m-1 ≤ m := by dsimp [m]; omega
      have lm := Nat.log_mono_right (b := 2) half
      change Nat.log 2 (n-m-1) ≤ Nat.log 2 (n/2) at lm
      by_cases h : n < 2
      · have : n = 1 := by omega
        subst n
        simp [boundary]
      · rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n)]
        change (boundary p (start+m+1) (n-m-1)).2 + 1 ≤ _
        omega
    | false =>
      simp only [e,Bool.false_eq_true,if_false]
      have le := boundary_probes p start (n/2)
      by_cases h : n < 2
      · have : n = 1 := by omega
        subst n
        simp [boundary]
      · rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n)]
        omega
termination_by n
decreasing_by all_goals omega

/-- Numerical representation of the first `depth` bits of a word. -/
def wordPrefix (width depth x : ℕ) : ℕ := x / 2^(width-depth)

theorem prefix_coarsen (width i j x : ℕ) (h : i ≤ j) (hj : j ≤ width) :
    wordPrefix width i x = wordPrefix width j x / 2^(j-i) := by
  unfold wordPrefix
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2
  omega

/-- The finite list models the perfect-hash dictionary extensionally.
One entry is charged per stored prefix before duplicate removal. -/
def prefixes (width : ℕ) (keys : List ℕ) : List (ℕ × ℕ) :=
  keys.flatMap fun x => (List.range width).map fun i => (i+1, wordPrefix width (i+1) x)

theorem prefix_space (width : ℕ) (keys : List ℕ) : (prefixes width keys).length = keys.length*width := by
  induction keys with
  | nil => simp [prefixes]
  | cons x xs ih =>
    change ((List.range width).map (fun i => (i+1,wordPrefix width (i+1) x)) ++ prefixes width xs).length = _
    simp [Nat.succ_mul,Nat.add_comm,ih]

/-- Root existence is implicit and each non-root prefix is looked up in
the dictionary. This reference implementation uses exact list membership. -/
def present (width x : ℕ) (keys : List ℕ) (i : ℕ) : Bool :=
  if i = 0 then keys.any (fun k => wordPrefix width i k == wordPrefix width i x) else (prefixes width keys).contains (i, wordPrefix width i x)

theorem present_spec (width x : ℕ) (keys : List ℕ) (i : ℕ) (hi : i ≤ width) :
    present width x keys i = true ↔ ∃ k ∈ keys, wordPrefix width i k = wordPrefix width i x := by
  by_cases h : i = 0
  · subst i
    simp [present,List.any_eq_true]
  · simp only [present,if_neg h,List.contains_iff_mem,prefixes,List.mem_flatMap,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨k,hk,j,_,e⟩
      exact ⟨k,hk,(by simp only [Prod.mk.injEq] at e; simpa [e.1] using e.2)⟩
    · rintro ⟨k,hk,e⟩
      exact ⟨k,hk,i-1,by omega,by rw [show i-1+1 = i by omega,e]⟩

theorem present_width (width x : ℕ) (keys : List ℕ) (j : ℕ)
    (h : present width x keys j = true) : j ≤ width := by
  by_cases z : j = 0
  · omega
  · simp only [present,if_neg z,List.contains_iff_mem,prefixes,List.mem_flatMap,List.mem_map,List.mem_range] at h
    obtain ⟨_,_,a,ah,e⟩ := h
    simp only [Prod.mk.injEq] at e
    omega

theorem present_monotone (width x : ℕ) (keys : List ℕ) :
    ∀ i j, i ≤ j → present width x keys j = true → present width x keys i = true := by
  intro i j le hj
  have jw := present_width width x keys j hj
  obtain ⟨k,hk,h⟩ := (present_spec width x keys j jw).mp hj
  refine (present_spec width x keys i (le.trans jw)).mpr ⟨k,hk,?_⟩
  rw [prefix_coarsen width i j k le jw,prefix_coarsen width i j x le jw,h]

def prefixBoundary (width x : ℕ) (keys : List ℕ) : ℕ × ℕ :=
  boundary (present width x keys) 0 (width+1)

theorem prefixBoundary_spec (width x : ℕ) (keys : List ℕ) :
    IsBoundary (present width x keys) 0 (width+1) (prefixBoundary width x keys).1 :=
  boundary_spec _ (present_monotone width x keys) _ _

theorem prefixBoundary_probes (width x : ℕ) (keys : List ℕ) :
    (prefixBoundary width x keys).2 ≤ Nat.log 2 (width+1)+1 :=
  boundary_probes _ _ _

theorem full_prefix_correct (width x : ℕ) (keys : List ℕ) :
    present width x keys width = true ↔ x ∈ keys := by
  simpa [wordPrefix] using present_spec width x keys width (Nat.le_refl width)

/-- Charged slots in an x-fast index, including its constant-size root metadata. -/
def prefixFootprint (width : ℕ) (keys : List ℕ) : ℕ :=
  (prefixes width keys).length + 1

/-- If all clusters except possibly one have at least half the target
size, the prefix index takes linear space. `exceptions` is the allowance
for that final cluster. -/
theorem yfast_linear_space (n width reps : ℕ) (h : reps*width ≤ 2*n+width) :
    n + reps*width + 1 ≤ 3*n+width+1 := by omega

theorem yfast_equal_space (width : ℕ) (reps keys : List ℕ) (size : reps.length*width = keys.length) :
    keys.length + prefixFootprint width reps = 2*keys.length+1 := by
  simp [prefixFootprint,prefix_space,size]
  omega


/-- The non-root entries contributed by one key, used for one increment
or decrement of its prefix multiplicities. -/
def keyPath (width x : ℕ) : List (ℕ × ℕ) := prefixes width [x]

theorem keyPath_length (width x : ℕ) : (keyPath width x).length = width := by
  simp [keyPath,prefix_space]

theorem insert_prefixes (width x : ℕ) (keys : List ℕ) :
    prefixes width (x::keys) = keyPath width x ++ prefixes width keys := by
  simp [prefixes,keyPath]

/-- Search over arbitrary dictionary storage, charging one lookup per
boolean test. -/
def prefixBoundaryWith (width x : ℕ) (lookup : ℕ × ℕ → Bool) : ℕ × ℕ :=
  boundary (fun i => lookup (i,wordPrefix width i x)) 0 (width+1)

theorem dictionary_refinement (width x : ℕ) (keys : List ℕ) (lookup : ℕ × ℕ → Bool)
    (h : ∀ i, lookup (i,wordPrefix width i x) = present width x keys i) :
    prefixBoundaryWith width x lookup = prefixBoundary width x keys := by
  unfold prefixBoundaryWith prefixBoundary
  rw [funext h]

theorem dictionary_probes (width x : ℕ) (lookup : ℕ × ℕ → Bool) :
    (prefixBoundaryWith width x lookup).2 ≤ Nat.log 2 (width+1)+1 :=
  boundary_probes _ _ _

/-- All keys that share the deepest existing prefix lie on the same side
of a missing next-bit branch. -/
theorem missing_branch_side (width x : ℕ) (keys : List ℕ) (i : ℕ) (hi : i < width)
    (miss : present width x keys (i+1) = false) :
    ∀ k ∈ keys, wordPrefix width i k = wordPrefix width i x →
    if wordPrefix width (i+1) x % 2 = 0 then x < k else k < x := by
  intro k hk eq
  have ne : wordPrefix width (i+1) k ≠ wordPrefix width (i+1) x := by
    intro e
    have := (present_spec width x keys (i+1) (by omega)).mpr ⟨k,hk,e⟩
    rw [miss] at this
    contradiction
  rw [prefix_coarsen width i (i+1) k (by omega) (by omega),
    prefix_coarsen width i (i+1) x (by omega) (by omega)] at eq
  have d : i+1-i = 1 := by omega
  rw [d] at eq
  change wordPrefix width (i+1) k / 2 = wordPrefix width (i+1) x / 2 at eq
  split
  · have lt : wordPrefix width (i+1) x < wordPrefix width (i+1) k := by omega
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.div_le_div_right h)) lt
  · have lt : wordPrefix width (i+1) k < wordPrefix width (i+1) x := by omega
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.div_le_div_right h)) lt

end CLRS.VEB.YFast
