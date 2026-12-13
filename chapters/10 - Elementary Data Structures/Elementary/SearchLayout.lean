import Elementary.SearchProbability

/-! Compact array addresses, successor pointers, and sorted ranks. The
address permutation is a correctness witness. Search itself reads only
the key array and follows the supplied next pointers. -/
namespace CLRS.Elementary.CompactSearch

variable {α : Type*} [LinearOrder α] {n : ℕ}

structure Compact (α : Type*) (n : ℕ) where
  key : Fin n → α
  next : Fin n → Option (Fin n)
  first : Option (Fin n)

def address (e : Fin n ≃ Fin n) (r : ℕ) : Option (Fin n) :=
  if h : r < n then some (e ⟨r,h⟩) else none

/-- The order ranks enumerate exactly the occupied positions, starting at
the list head and following every next pointer to NIL. -/
structure Layout (A : Compact α n) (e : Fin n ≃ Fin n) : Prop where
  first : A.first = address e 0
  next : ∀ i : Fin n, A.next (e i) = address e (i.val+1)
  increasing : StrictMono fun i : Fin n => A.key (e i)

/-- Candidate immediately following the loop and the number of loop
iterations. The first pointer `i` and sample addresses are physical. -/
def execute (A : Compact α n) (query : α) :
    List (Fin n) → Option (Fin n) → Option (Fin n) × ℕ
  | j :: js, some i =>
    if A.key i < query then
      let p := if A.key i < A.key j ∧ A.key j ≤ query then j else i
      if A.key p = query then (some p, 1)
      else
        let tail := execute A query js (A.next p)
        (tail.1, tail.2 + 1)
    else (some i, 0)
  | _, i => (i, 0)

/-- The final equality test in the printed pseudocode. -/
def finish (A : Compact α n) (query : α) (i : Option (Fin n)) : Option (Fin n) :=
  i.filter (fun j => A.key j = query)

def ranks (e : Fin n ≃ Fin n) (js : List (Fin n)) : List ℕ :=
  js.map fun j => (e.symm j).val

theorem execute_rank {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (q : Fin n) (js : List (Fin n)) (i : Fin n) (hi : i ≤ q) (fuel : q.val-i.val ≤ js.length) :
    execute A (A.key (e q)) js (some (e i)) =
      (address e (interleaved q.val (ranks e js) i.val).1,
        (interleaved q.val (ranks e js) i.val).2) := by
  induction js generalizing i with
  | nil =>
    have ieq : i = q := Fin.ext (by
      have h : i.val ≤ q.val := hi
      simp only [List.length_nil] at fuel
      omega)
    subst i
    simp [execute, ranks, interleaved, sequential, address, q.isLt]
  | cons j js ih =>
    let k := e.symm j
    have ej : e k = j := e.apply_symm_apply j
    have hin : i.val ≤ q.val := hi
    have hiq : (A.key (e i) < A.key (e q)) ↔ i.val < q.val :=
      layout.increasing.lt_iff_lt
    rw [show j = e k by exact ej.symm]
    have ek : (e.symm (e k)).val = k.val := by simp
    simp only [ranks, List.map_cons, ek, execute, interleaved]
    by_cases hlt : i.val < q.val
    · simp only [hiq, if_pos hlt, layout.increasing.lt_iff_lt, layout.increasing.le_iff_le]
      by_cases hj : i.val < k.val ∧ k.val ≤ q.val
      · have hj' : i < k ∧ k ≤ q := hj
        have eqq : A.key (e k) = A.key (e q) ↔ k = q := layout.increasing.injective.eq_iff
        simp only [jump, if_pos hj, if_pos hj', eqq]
        by_cases hkq : k = q
        · rw [hkq]
          simp [address, q.isLt]
        · have hv : k.val ≠ q.val := fun h => hkq (Fin.ext h)
          let r : Fin n := ⟨k.val+1, by have := q.isLt; omega⟩
          have hr : r ≤ q := show r.val ≤ q.val from by
            dsimp [r]
            omega
          have hlen : q.val - r.val ≤ js.length := by
            dsimp [r]
            simp only [List.length_cons] at fuel
            omega
          have next : A.next (e k) = some (e r) := by
            rw [layout.next]
            simp [address, r, r.isLt]
          simp only [hkq, hv, if_false, next]
          have result := ih r hr hlen
          have rr : r.val = k.val + 1 := rfl
          rw [rr] at result
          change execute A (A.key (e q)) js (some (e r)) = _ at result
          change _ = (address e (interleaved q.val (ranks e js) (k.val+1)).1,
                       (interleaved q.val (ranks e js) (k.val+1)).2+1)
          rw [result]
      · have hj' : ¬ (i < k ∧ k ≤ q) := hj
        have eqq : A.key (e i) = A.key (e q) ↔ i = q := layout.increasing.injective.eq_iff
        simp only [jump, if_neg hj, if_neg hj', eqq]
        have hne : i ≠ q := by intro h; exact Nat.ne_of_lt hlt (congrArg Fin.val h)
        let r : Fin n := ⟨i.val+1, by have := q.isLt; omega⟩
        have hr : r ≤ q := show r.val ≤ q.val from by
          dsimp [r]
          omega
        have hlen : q.val - r.val ≤ js.length := by
          dsimp [r]
          simp only [List.length_cons] at fuel
          omega
        have next : A.next (e i) = some (e r) := by
          rw [layout.next]
          simp [address, r, r.isLt]
        simp only [hne, Nat.ne_of_lt hlt, if_false, next]
        have result := ih r hr hlen
        have rr : r.val = i.val + 1 := rfl
        rw [rr] at result
        change _ = (address e (interleaved q.val (ranks e js) (i.val+1)).1,
                     (interleaved q.val (ranks e js) (i.val+1)).2+1)
        rw [result]
    · simp [hiq, hlt, address, i.isLt]

theorem execute_finds {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (q : Fin n) (js : List (Fin n)) (fuel : n ≤ js.length) :
    finish A (A.key (e q)) (execute A (A.key (e q)) js A.first).1 = some (e q) := by
  let z : Fin n := ⟨0, by have := q.isLt; omega⟩
  have hq : (0:ℕ) ≤ q.val := Nat.zero_le _
  have hlen : q.val-z.val ≤ js.length := by have := q.isLt; omega
  have hz : z ≤ q := hq
  have first : A.first = some (e z) := by rw [layout.first]; simp [address, z, z.isLt]
  rw [first, execute_rank layout q js z hz hlen, (interleaved_spec _ hz).1]
  simp [address, q.isLt, finish]


/-- For an all-equal input below the query, every tape long enough for the
loop yields the full sequential scan. -/
theorem duplicate_chain {A : Compact α n} {e : Fin n ≃ Fin n} {k query : α}
    (hnxt : ∀ i : Fin n, A.next (e i) = address e (i.val+1))
    (constant : ∀ i, A.key i = k) (under : k < query) (draws : List (Fin n))
    (r : ℕ) (fuel : n-r ≤ draws.length) :
    execute A query draws (address e r) = (none,n-r) := by
  induction draws generalizing r with
  | nil =>
    simp [execute, address, show ¬ r < n by simp only [List.length_nil] at fuel; omega,
      show n - r = 0 by simpa using fuel]
  | cons j js ih =>
    by_cases h : r < n
    · rw [show address e r = some (e ⟨r,h⟩) by simp [address,h]]
      have tail := ih (r+1) (by simp only [List.length_cons] at fuel; omega)
      simp [execute, constant, under, under.ne, hnxt, tail]
      omega
    · simp [address,h,execute,show n-r = 0 by omega]

/-- Independently sampled physical addresses, with one count for every tape. -/
def physicalMass (n : ℕ) : ℕ → (List (Fin n) → ℕ) → ℕ
  | 0, f => f []
  | t+1, f => ∑ j : Fin n, physicalMass n t (fun js => f (j::js))

theorem physicalMass_congr (n t : ℕ) {f g : List (Fin n) → ℕ}
    (h : ∀ js, js.length = t → f js = g js) :
    physicalMass n t f = physicalMass n t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    simp only [physicalMass]
    exact Finset.sum_congr rfl fun j _ => ih fun js hjs => h (j::js) (by simp [hjs])

theorem physicalMass_rank (e : Fin n ≃ Fin n) (t : ℕ) (f : List ℕ → ℕ) :
    physicalMass n t (fun js => f (ranks e js)) = mass n t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [physicalMass, mass, ranks, List.map_cons]
    have rewrite (j : Fin n) :
        physicalMass n t (fun js => f ((e.symm j).val :: js.map fun k => (e.symm k).val)) =
          mass n t (fun js => f ((e.symm j).val :: js)) :=
      ih (fun js => f ((e.symm j).val :: js))
    simp only [rewrite]
    rw [Equiv.sum_comp e.symm (fun j : Fin n => mass n t (fun js => f (j.val :: js)))]
    symm
    apply Finset.sum_bij (fun j hj => (⟨j,Finset.mem_range.mp hj⟩ : Fin n))
    · intro j hj
      simp
    · intro a ha b hb eq
      exact congrArg Fin.val eq
    · intro j _
      exact ⟨j.val,Finset.mem_range.mpr j.isLt,Fin.ext rfl⟩
    · intros
      rfl

/-- The expected physical loop count agrees with the sorted-rank computation,
including the fact that uniform draws are preserved by any layout. -/
theorem physical_mean_rank {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (q : Fin n) :
    (physicalMass n n (fun js => (execute A (A.key (e q)) js A.first).2):ℚ)/(n:ℚ)^n =
      mean n n (fun js => (interleaved q.val js 0).2) := by
  unfold mean
  rw [← physicalMass_rank e]
  have eq : physicalMass n n (fun js => (execute A (A.key (e q)) js A.first).2) =
      physicalMass n n (fun js => (interleaved q.val (ranks e js) 0).2) := by
    apply physicalMass_congr
    intro js hjs
    let z : Fin n := ⟨0, by have := q.isLt; omega⟩
    have hz : z ≤ q := Nat.zero_le _
    have fuel : q.val-z.val ≤ js.length := by have := q.isLt; omega
    have first : A.first = some (e z) := by rw [layout.first]; simp [address, z, z.isLt]
    rw [first, execute_rank layout q js z hz fuel]
  rw [eq]

theorem physical_mean_sqrt {A : Compact α n} {e : Fin n ≃ Fin n} (layout : Layout A e)
    (q : Fin n) :
    (physicalMass n n (fun js => (execute A (A.key (e q)) js A.first).2):ℚ)/(n:ℚ)^n ≤
      3*(n.sqrt:ℚ) := by
  rw [physical_mean_rank layout]
  exact mean_interleaved_sqrt q.isLt


theorem physicalMass_mono (n t : ℕ) {f g : List (Fin n) → ℕ}
    (h : ∀ js, js.length = t → f js ≤ g js) :
    physicalMass n t f ≤ physicalMass n t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    simp only [physicalMass]
    exact Finset.sum_le_sum fun j _ => ih fun js hjs => h (j::js) (by simp [hjs])

theorem physicalMass_const (n t c : ℕ) :
    physicalMass n t (fun _ => c) = c * n ^ t := by
  rw [← mass_const, ← physicalMass_rank (Equiv.refl (Fin n))]

theorem physicalMass_add (n t : ℕ) (f g : List (Fin n) → ℕ) :
    physicalMass n t (fun js => f js + g js) =
      physicalMass n t f + physicalMass n t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp [physicalMass, ih, Finset.sum_add_distrib]

theorem physical_mean_add_const {n : ℕ} (hn : 0 < n) (t c : ℕ) (f : List (Fin n) → ℕ) :
    (physicalMass n t (fun js => f js + c):ℚ)/(n:ℚ)^t =
      (physicalMass n t f:ℚ)/(n:ℚ)^t + c := by
  rw [physicalMass_add, physicalMass_const]
  push_cast
  rw [add_div, mul_div_cancel_right₀]
  exact pow_ne_zero t (by exact_mod_cast hn.ne')

theorem physical_mean_le_add {n : ℕ} (hn : 0 < n) (t : ℕ) (c : ℕ)
    (f g : List (Fin n) → ℕ) (h : ∀ js, js.length = t → f js ≤ g js + c) :
    (physicalMass n t f:ℚ)/(n:ℚ)^t ≤
      (physicalMass n t g:ℚ)/(n:ℚ)^t + c := by
  rw [← physical_mean_add_const hn t c g]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast physicalMass_mono n t h
  · positivity

/-- The expected number of random-loop iterations is exactly `n` on
an all-equal linked list with an unsuccessful query greater than its key. -/
theorem duplicate_mean {A : Compact α n} {e : Fin n ≃ Fin n} {k query : α}
    (hn : 0 < n) (head : A.first = address e 0)
    (hnxt : ∀ i : Fin n, A.next (e i) = address e (i.val+1))
    (constant : ∀ i, A.key i = k) (under : k < query) :
    (physicalMass n n (fun js => (execute A query js A.first).2):ℚ)/(n:ℚ)^n = n := by
  have count : physicalMass n n (fun js => (execute A query js A.first).2) =
      physicalMass n n (fun _ => n) := by
    apply physicalMass_congr
    intro js hjs
    rw [head, duplicate_chain hnxt constant under js 0 (by simp [hjs])]
    simp
  rw [count, physicalMass_const]
  push_cast
  apply mul_div_cancel_right₀
  exact pow_ne_zero _ (by exact_mod_cast hn.ne')

end CLRS.Elementary.CompactSearch
