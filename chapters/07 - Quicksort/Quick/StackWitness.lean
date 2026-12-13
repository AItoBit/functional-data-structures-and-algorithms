import Quick.StackBounds

namespace CLRS.Quick.Stack

open Core
variable {α : Type*} [LinearOrder α]

theorem peak_preserved (shorter : Bool) (p r : ℕ) (A : Arr α) (frame peak cost : ℕ) :
    peak ≤ (run shorter p r A frame peak cost).depth := by
  rw [run]
  split
  · rename_i h
    let z := partition p r A
    have hz := (partition_spec p r A h.2.le).1
    dsimp only
    split
    · let B := run shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      exact ((le_max_left peak (frame+1)).trans
        (peak_preserved shorter (z.1+1) r z.2 (frame+1) (max peak (frame+1)) (cost+r-p))).trans
        (peak_preserved shorter p (z.1-1) B.out frame B.depth B.cost)
    · let B := run shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p)
      exact ((le_max_left peak (frame+1)).trans
        (peak_preserved shorter p (z.1-1) z.2 (frame+1) (max peak (frame+1)) (cost+r-p))).trans
        (peak_preserved shorter (z.1+1) r B.out frame B.depth B.cost)
  · exact le_rfl
termination_by len p r
decreasing_by all_goals have := hz.1; have := hz.2.1; unfold len; omega

theorem scan_right (r : ℕ) (x : α) (i j f : ℕ) (A : Arr α)
    (h : ∀ k, j ≤ k → k < j+f → x < A k) :
    scan r x f i j A = (i,A) := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    rw [scan,if_neg (not_le_of_gt (h j le_rfl (by omega)))]
    exact ih _ (fun k a b => h k (by omega) (by omega))

theorem scan_append (r : ℕ) (x : α) (f g i j : ℕ) (A : Arr α) :
    scan r x (f+g) i j A =
      let z := scan r x f i j A
      scan r x g z.1 (j+f) z.2 := by
  induction f generalizing i j A with
  | zero => simp [scan]
  | succ f ih =>
    rw [show f+1+g = (f+g)+1 by omega,scan,scan]
    split <;> (rw [ih]; simp only [show j+1+f = j+(f+1) by omega])

/-- If all small entries already form the initial prefix, the only
nontrivial swap is the final one that places the pivot. -/
theorem partition_prefix (p q r : ℕ) (A : Arr α) (hp : p ≤ q) (hq : q ≤ r)
    (lo : ∀ k, p ≤ k → k < q → A k ≤ A r)
    (hi : ∀ k, q ≤ k → k < r → A r < A k) :
    partition p r A = (q,swap A q r) := by
  unfold partition
  rw [show r-p = (q-p)+(r-q) by omega,scan_append,
    scan_self r (A r) p (q-p) A (by simpa [Nat.add_sub_of_le hp] using lo)]
  rw [Nat.add_sub_of_le hp]
  change ((scan r (A r) (r-q) q q A).1,
    swap (scan r (A r) (r-q) q q A).2 (scan r (A r) (r-q) q q A).1 r) = _
  rw [scan_right r (A r) q q (r-q) A (by simpa [Nat.add_sub_of_le hq] using hi)]

private theorem extend_family {k p q r : ℕ} {L : Arr ℕ}
    (hp : 0 < p) (pl : p < q) (qr : q < r) (bal : q-p ≤ r-q)
    (lb : ∀ i, p ≤ i → i ≤ q-1 → p ≤ L i ∧ L i ≤ q-1)
    (lh : ∀ A : Arr ℕ, (∀ i, p ≤ i → i ≤ q-1 → A i = L i) →
      ∀ frame peak cost, frame ≤ peak →
        frame+k ≤ (run true p (q-1) A frame peak cost).depth) :
    ∃ B : Arr ℕ, (∀ i, p ≤ i → i ≤ r → p ≤ B i ∧ B i ≤ r) ∧
      ∀ A : Arr ℕ, (∀ i, p ≤ i → i ≤ r → A i = B i) →
        ∀ frame peak cost, frame ≤ peak →
          frame+(k+1) ≤ (run true p r A frame peak cost).depth := by
  let T (i : ℕ) := if i < q then L i else i
  let B := swap T q r
  change ∃ B : Arr ℕ, (∀ i, p ≤ i → i ≤ r → p ≤ B i ∧ B i ≤ r) ∧
    ∀ A : Arr ℕ, (∀ i, p ≤ i → i ≤ r → A i = B i) →
      ∀ frame peak cost, frame ≤ peak →
        frame+(k+1) ≤ (run true p r A frame peak cost).depth
  refine ⟨B,?_,?_⟩
  · intro i a b
    by_cases iq : i = q
    · subst i; change p ≤ swap T q r q ∧ swap T q r q ≤ r
      simp [T,not_lt_of_ge qr.le]
      omega
    · by_cases ir : i = r
      · subst i; change p ≤ swap T q r r ∧ swap T q r r ≤ r
        simp [T]; omega
      · change p ≤ swap T q r i ∧ swap T q r i ≤ r
        rw [swap_other T iq ir]
        by_cases h : i < q
        · have hh := lb i a (by omega)
          simp [T,h]; omega
        · simp [T,h,a,b]
  · intro A aeq frame peak cost M
    have ar : A r = q := by
      rw [aeq r (by omega) le_rfl]
      change swap T q r r = q
      simp [T]
    have al (i : ℕ) (ip : p ≤ i) (iq : i < q) : A i = L i := by
      rw [aeq i ip (by omega)]
      change swap T q r i = L i
      rw [swap_other T (by omega) (by omega)]
      simp [T,iq]
    have lo (i : ℕ) (ip : p ≤ i) (iq : i < q) : A i ≤ A r := by
      rw [ar,al i ip iq]
      have hh := lb i ip (by omega)
      omega
    have hi (i : ℕ) (iq : q ≤ i) (ir : i < r) : A r < A i := by
      rw [ar,aeq i (by omega) (by omega)]
      change q < swap T q r i
      by_cases e : i = q
      · subst i
        simpa [T,not_lt_of_ge qr.le] using qr
      · rw [swap_other T e (by omega)]
        simpa [T,not_lt_of_ge iq] using (show q < i by omega)
    rw [run,dif_pos (show 0 < p ∧ p < r from ⟨hp,by omega⟩)]
    dsimp only
    rw [partition_prefix p q r A pl.le qr.le lo hi]
    simp only [smallRight,not_lt_of_ge bal,decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    let C := run true p (q-1) (swap A q r) (frame+1) (max peak (frame+1)) (cost+r-p)
    have hd : frame+1+k ≤ C.depth :=
      lh (swap A q r) (fun i a b => by rw [swap_other A (by omega) (by omega),al i a (by omega)])
        (frame+1) (max peak (frame+1)) (cost+r-p) (le_max_right _ _)
    change frame+(k+1) ≤ (run true (q+1) r C.out frame C.depth C.cost).depth
    exact (by omega : frame+(k+1) ≤ C.depth).trans
      (peak_preserved true (q+1) r C.out frame C.depth C.cost)

/-- A perfectly balanced family attains logarithmic stack depth for
the actual Lomuto procedure. Indices themselves are the available keys. -/
theorem balanced_family (k p : ℕ) (hp : 0 < p) :
    let r := p+2^(k+1)-2
    ∃ B : Arr ℕ, (∀ i, p ≤ i → i ≤ r → p ≤ B i ∧ B i ≤ r) ∧
      ∀ A : Arr ℕ, (∀ i, p ≤ i → i ≤ r → A i = B i) →
        ∀ frame peak cost, frame ≤ peak →
          frame+k ≤ (run true p r A frame peak cost).depth := by
  induction k with
  | zero =>
    refine ⟨id,?_,?_⟩
    · intro i a b
      exact ⟨a,b⟩
    · intro A h frame peak cost M
      simpa using M.trans (peak_preserved true p (p+2^(0+1)-2) A frame peak cost)
  | succ k ih =>
    let q := p+2^(k+1)-1
    let r := p+2^(k+2)-2
    have ev : 2^(k+2) = 2^(k+1)*2 := Nat.pow_succ _ _
    have pw : 0 < 2^(k+1) := Nat.two_pow_pos _
    have pl : p < q := by
      have e : 2 ≤ 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
      unfold q
      omega
    have qr : q < r := by unfold q r; rw [ev]; omega
    have hx : q-1 = p+2^(k+1)-2 := by unfold q; omega
    have bal : r-q = q-p := by unfold r q; rw [ev]; omega
    obtain ⟨L, lb, lh⟩ := ih
    rw [← hx] at lb lh
    exact extend_family hp pl qr bal.ge lb lh

theorem smaller_log_witness (k : ℕ) :
    ∃ A : Arr ℕ, k+1 ≤ (smallerFirst 1 (2^(k+1)-1) A).depth := by
  obtain ⟨A,_,h⟩ := balanced_family k 1 (by decide)
  refine ⟨A,?_⟩
  have e : 1+2^(k+1)-2 = 2^(k+1)-1 := by omega
  rw [e] at h
  simpa [smallerFirst,Nat.add_comm] using h A (fun _ _ _ => rfl) 1 1 0 le_rfl

/-- The matching logarithmic lower bound holds at every positive size.
The right child may be larger than the left balanced child. -/
theorem smaller_log_all (n : ℕ) :
    ∃ A : Arr ℕ, Nat.log 2 (n+1) ≤ (smallerFirst 1 n A).depth := by
  let k := Nat.log 2 (n+1)
  have ht := Nat.pow_log_le_self 2 (show n+1 ≠ 0 by omega)
  cases eq : k with
  | zero =>
    exact ⟨id,by omega⟩
  | succ k' =>
    cases k' with
    | zero =>
      refine ⟨id,?_⟩
      change k ≤ _
      rw [eq]
      exact peak_preserved true 1 n id 1 1 0
    | succ h =>
      have pw := Nat.two_pow_pos h
      have ht' : 2^(h+1+1) ≤ n+1 := by
        change 2^k ≤ n+1 at ht
        rwa [eq] at ht
      let q := 2^(h+1)
      have qe : q = 2^h*2 := Nat.pow_succ _ _
      have e : 2*q ≤ n+1 := by rw [Nat.pow_succ,Nat.mul_comm] at ht'; exact ht'
      have qq : 1 < q := by omega
      obtain ⟨L, lb, lh⟩ := balanced_family h 1 (by decide)
      have el : 1+2^(h+1)-2 = q-1 := by change 1+q-2 = q-1; omega
      rw [el] at lb lh
      obtain ⟨B,_,hb⟩ := extend_family (r:=n) (by decide) qq (by omega) (by omega) lb lh
      refine ⟨B,?_⟩
      change k ≤ _
      rw [eq]
      have hB := hb B (fun _ _ _ => rfl) 1 1 0 le_rfl
      unfold smallerFirst
      omega

end CLRS.Quick.Stack
