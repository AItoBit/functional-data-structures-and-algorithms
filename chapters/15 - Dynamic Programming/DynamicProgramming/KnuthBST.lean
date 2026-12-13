import DynamicProgramming.OptimalBST

namespace CLRS.DynamicProgramming.OptimalBST

theorem candidate_mem (a : Table) (i n : ℕ) (w : ℚ) (k : ℕ) (hk : k ≤ n) :
    candidate a i n w k ∈ candidate a i n w n ::
      (List.range n).map (candidate a i n w) := by
  by_cases e : k=n
  · simp [e]
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)

theorem choose_hit (p q : ℕ → ℚ) (i n : ℕ) (a : Table) :
    (choose p q i n a).split ≤ n ∧ choose p q i n a =
      candidate a i n (newWeight p q i n a) (choose p q i n a).split := by
  let w := newWeight p q i n a
  have hm := best_mem (candidate a i n w n) ((List.range n).map (candidate a i n w))
  change choose p q i n a ∈ _ at hm
  rcases List.mem_cons.mp hm with e | e
  · exact ⟨e ▸ le_rfl, e.trans (by rw [e]; rfl)⟩
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp e
    have r : (choose p q i n a).split = k := by rw [← e]; rfl
    exact ⟨r ▸ (List.mem_range.mp hk).le, by rw [r]; exact e.symm⟩

def chooseWithin (p q : ℕ → ℚ) (i n : ℕ) (a : Table) (lo hi : ℕ) : Cell :=
  let w := newWeight p q i n a
  best (candidate a i n w lo) ((List.range' (lo+1) (hi-lo)).map (candidate a i n w))

theorem window_mem (a : Table) (i n : ℕ) (w : ℚ) (lo hi k : ℕ)
    (low : lo ≤ k) (high : k ≤ hi) :
    candidate a i n w k ∈ candidate a i n w lo ::
      (List.range' (lo+1) (hi-lo)).map (candidate a i n w) := by
  by_cases e : k=lo
  · simp [e]
  · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,?_,rfl⟩)
    rw [List.mem_range']
    exact ⟨k-(lo+1),by omega,by simp; omega⟩

theorem window_hit (p q : ℕ → ℚ) (i n : ℕ) (a : Table) (lo hi : ℕ) (h : lo ≤ hi) :
    (chooseWithin p q i n a lo hi).split ≤ hi ∧ chooseWithin p q i n a lo hi =
      candidate a i n (newWeight p q i n a) (chooseWithin p q i n a lo hi).split := by
  let w := newWeight p q i n a
  have hm := best_mem (candidate a i n w lo) ((List.range' (lo+1) (hi-lo)).map (candidate a i n w))
  change chooseWithin p q i n a lo hi ∈ _ at hm
  rcases List.mem_cons.mp hm with e | e
  · exact ⟨e ▸ h, e.trans (by rw [e]; rfl)⟩
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp e
    obtain ⟨j,hj,hk⟩ := List.mem_range'.mp hk
    have r : (chooseWithin p q i n a lo hi).split = k := by rw [← e]; rfl
    exact ⟨by simp at hk; omega, by rw [r]; exact e.symm⟩

theorem window_exact (p q : ℕ → ℚ) (i n : ℕ) (a : Table) (lo hi : ℕ)
    (hlo : lo ≤ (choose p q i n a).split) (hhi : (choose p q i n a).split ≤ hi)
    (hin : hi ≤ n) :
    chooseWithin p q i n a lo hi = choose p q i n a := by
  let u := choose p q i n a
  let v := chooseWithin p q i n a lo hi
  let w := newWeight p q i n a
  have eu := (choose_hit p q i n a).2
  have hv := window_hit p q i n a lo hi (hlo.trans hhi)
  have pvu : Prefers v u := by
    change Prefers v (choose p q i n a)
    rw [eu]
    exact best_prefers _ _ _ (window_mem a i n w lo hi u.split hlo hhi)
  have puv : Prefers u v := by
    change Prefers u (chooseWithin p q i n a lo hi)
    rw [hv.2]
    exact best_prefers _ _ _ (candidate_mem a i n w v.split (hv.1.trans hin))
  have score := le_antisymm pvu.1 puv.1
  have split := le_antisymm (pvu.2 score) (puv.2 score.symm)
  exact hv.2.trans ((congrArg (candidate a i n w) split).trans eu.symm)

theorem get_next (p q : ℕ → ℚ) (N i n : ℕ) (h : i+n+1 ≤ N) :
    get (table p q N (n+1)) i (n+1) = choose p q i n (table p q N n) := by
  have h' : i < N-n := by omega
  change get ((table p q N n).push (Array.ofFn (fun j : Fin (N-n) => choose p q j n (table p q N n)))) i (n+1) = _
  simp only [get, Array.getElem?_push, table_size, if_pos rfl, Option.getD_some]
  simp [h']

/-- Knuth's root monotonicity hypothesis, stated for leftmost minimizing
roots. This is the external result supplied by Exercise 15.5-4. -/
def RootLaw (p q : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ i n, i+n+1 ≤ N → 0<n →
    (get (table p q N n) i n).split ≤ (get (table p q N (n+1)) i (n+1)).split ∧
    (get (table p q N (n+1)) i (n+1)).split ≤ (get (table p q N n) (i+1) n).split + 1

def loBound (a : Table) (i n : ℕ) := min n (get a i n).split
def hiBound (a : Table) (i n : ℕ) := min n ((get a (i+1) n).split+1)

def knuthTable (p q : ℕ → ℚ) (N : ℕ) : ℕ → Table
  | 0 => table p q N 0
  | n+1 =>
      let a := knuthTable p q N n
      a.push (Array.ofFn fun i : Fin (N-n) => chooseWithin p q i n a (loBound a i n) (hiBound a i n))

theorem knuth_eq (p q : ℕ → ℚ) (N : ℕ) (law : RootLaw p q N) (n : ℕ) :
    knuthTable p q N n = table p q N n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [knuthTable, table, ih]
    congr 1
    apply congrArg Array.ofFn
    funext j
    have hj : (j : ℕ)+n+1 ≤ N := by have := j.isLt; omega
    apply window_exact
    · by_cases h : n=0
      · simp [loBound, h]
      · have l := (law j n hj (by omega)).1
        rw [get_next p q N j n hj] at l
        exact (min_le_right ..).trans l
    · apply le_min (choose_hit ..).1
      by_cases h : n=0
      · have b := (choose_hit p q j n (table p q N n)).1
        omega
      · have u := (law j n hj (by omega)).2
        rw [get_next p q N j n hj] at u
        exact u
    · exact min_le_left ..

def solveKnuth (p q : ℕ → ℚ) (n : ℕ) : Cell := get (knuthTable p q n n) 0 n

theorem solveKnuth_spec (p q : ℕ → ℚ) (n : ℕ) (law : RootLaw p q n) :
    Optimal p q 0 n (solveKnuth p q n) := by
  simpa [solveKnuth, knuth_eq p q n law n] using solve_spec p q n

/-- Count candidate roots across the next row in absolute root coordinates. -/
def windowTrials (roots : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => windowTrials roots k + (roots (k+1) - roots k + 1)

theorem windows_telescope (roots : ℕ → ℕ) (m : ℕ)
    (mono : ∀ i < m, roots i ≤ roots (i+1)) :
    windowTrials roots m + roots 0 = roots m + m := by
  induction m with
  | zero => simp [windowTrials]
  | succ m ih =>
    have h := ih (fun i hi => mono i (by omega))
    have step := mono m (by omega)
    simp only [windowTrials]
    omega

theorem windows_linear (roots : ℕ → ℕ) (m N : ℕ) (hm : m ≤ N)
    (mono : ∀ i < m, roots i ≤ roots (i+1)) (bound : roots m ≤ N) :
    windowTrials roots m ≤ 2*N := by
  have := windows_telescope roots m mono
  omega

end CLRS.DynamicProgramming.OptimalBST
