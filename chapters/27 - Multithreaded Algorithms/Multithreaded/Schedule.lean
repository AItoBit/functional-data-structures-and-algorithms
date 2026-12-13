import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Nodup

namespace CLRS.Multithreaded

variable {V : Type} [DecidableEq V] [PartialOrder V]

/-- The order on vertices is strict task precedence, including transitive
dependencies. A round may execute any tasks with no remaining predecessor. -/
def Ready (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ y < x

def ChainIn (S : Finset V) (xs : List V) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x ∈ S

theorem chain_card {S : Finset V} {xs : List V} (h : ChainIn S xs) :
    xs.length ≤ S.card := by
  have nd : xs.Nodup := h.1.imp (fun lt => ne_of_lt lt)
  rw [← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_card (fun x hx => h.2 x (List.mem_toFinset.mp hx))

noncomputable def span (S : Finset V) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ xs, ChainIn S xs ∧ xs.length = k) S.card

theorem chain_le_span {S : Finset V} {xs : List V} (h : ChainIn S xs) :
    xs.length ≤ span S := by
  classical
  exact Nat.le_findGreatest (P:=fun k => ∃ xs, ChainIn S xs ∧ xs.length = k)
    (chain_card h) ⟨xs,h,rfl⟩

theorem span_attained (S : Finset V) :
    ∃ xs, ChainIn S xs ∧ xs.length = span S := by
  classical
  exact Nat.findGreatest_spec (P:=fun k => ∃ xs, ChainIn S xs ∧ xs.length = k)
    (Nat.zero_le _) ⟨[],by simp [ChainIn],rfl⟩

theorem span_empty : span (∅ : Finset V) = 0 := by
  classical
  simp [span]

theorem span_mono {S T : Finset V} (sub : S ⊆ T) : span S ≤ span T := by
  obtain ⟨xs,h,e⟩ := span_attained S
  rw [← e]
  exact chain_le_span ⟨h.1,fun v hv => sub (h.2 v hv)⟩

theorem longest_starts_ready {S : Finset V} {x : V} {tail : List V}
    (chain : ChainIn S (x::tail)) (longest : (x::tail).length = span S) : Ready S x := by
  refine ⟨chain.2 x (by simp),?_⟩
  intro y hy lt
  have more : ChainIn S (y::x::tail) :=
    ⟨List.pairwise_cons.mpr ⟨fun z hz =>
      (List.mem_cons.mp hz).elim (fun e => e.symm ▸ lt)
        (fun hz => lt.trans ((List.pairwise_cons.mp chain.1).1 _ hz)),chain.1⟩,
      fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hy) (chain.2 z)⟩
  have impossible := chain_le_span more
  simp only [List.length_cons] at longest impossible
  omega

theorem span_drop_all_ready {S batch : Finset V}
    (nonempty : S.Nonempty) (takeAll : ∀ x, Ready S x → x ∈ batch) :
    span (S \ batch)+1 ≤ span S := by
  obtain ⟨xs,chain,len⟩ := span_attained (S \ batch)
  cases xs with
  | nil =>
    obtain ⟨x,hx⟩ := nonempty
    have b : 1 ≤ span S := chain_le_span (S:=S) (xs:=[x]) (by simp [ChainIn,hx])
    rw [← len]
    exact b
  | cons x tail =>
    have inside : (S \ batch) ⊆ S := Finset.sdiff_subset
    have first := Finset.mem_sdiff.mp (chain.2 x (by simp))
    have no : ¬ Ready S x := fun h => first.2 (takeAll x h)
    have earlier : ∃ y ∈ S, y < x := by
      classical
      by_cases existsEarlier : ∃ y ∈ S, y < x
      · exact existsEarlier
      · exact (no ⟨first.1,fun y hy lt => existsEarlier ⟨y,hy,lt⟩⟩).elim
    obtain ⟨y,hy,lt⟩ := earlier
    have new : ChainIn S (y::x::tail) :=
      ⟨List.pairwise_cons.mpr ⟨fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e.symm ▸ lt)
          (fun hz => lt.trans ((List.pairwise_cons.mp chain.1).1 _ hz)),chain.1⟩,
        fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hy)
          (fun hz => inside (chain.2 z hz))⟩
    have b := chain_le_span new
    simp only [List.length_cons] at b len
    omega

theorem span_drop_at_most_one {S batch : Finset V} (ready : ∀ x ∈ batch, Ready S x) :
    span S ≤ span (S \ batch)+1 := by
  obtain ⟨xs,chain,len⟩ := span_attained S
  cases xs with
  | nil => simp at len; omega
  | cons x tail =>
    have hx := chain.2 x (by simp)
    have th : ChainIn (S \ batch) tail := by
      refine ⟨(List.pairwise_cons.mp chain.1).2,?_⟩
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨chain.2 y (by simp [hy]),?_⟩
      intro hm
      exact (ready y hm).2 x hx ((List.pairwise_cons.mp chain.1).1 y hy)
    have b := chain_le_span th
    simp only [List.length_cons] at len
    omega

inductive Schedule (p : ℕ) : Finset V → ℕ → Prop
  | done : Schedule p ∅ 0
  | step {S batch : Finset V} {ticks : ℕ} :
      batch.card ≤ p → (∀ x ∈ batch, Ready S x) →
      Schedule p (S \ batch) ticks → Schedule p S (ticks+1)

inductive Greedy (p : ℕ) : Finset V → ℕ → Prop
  | done : Greedy p ∅ 0
  | step {S batch : Finset V} {ticks : ℕ} :
      batch.Nonempty → batch.card ≤ p → (∀ x ∈ batch, Ready S x) →
      (batch.card < p → ∀ x, Ready S x → x ∈ batch) →
      Greedy p (S \ batch) ticks → Greedy p S (ticks+1)

theorem ready_nonempty {S : Finset V} (h : S.Nonempty) : ∃ x, Ready S x := by
  obtain ⟨x,hx⟩ := h
  have pos : 1 ≤ span S := chain_le_span (S:=S) (xs:=[x]) (by simp [ChainIn,hx])
  obtain ⟨xs,chain,len⟩ := span_attained S
  cases xs with
  | nil => simp at len; omega
  | cons y ys => exact ⟨y,longest_starts_ready chain len⟩

theorem greedy_exists {p : ℕ} (hp : 0 < p) (S : Finset V) : ∃ t, Greedy p S t := by
  classical
  by_cases empty : S = ∅
  · subst S
    exact ⟨0,.done⟩
  let available := S.filter fun x => Ready S x
  have snd : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨x,hx⟩ := ready_nonempty snd
  have xmem : x ∈ available := Finset.mem_filter.mpr ⟨hx.1,hx⟩
  have positive : 0 < available.card := Finset.card_pos.mpr ⟨x,xmem⟩
  obtain ⟨batch,sub,count⟩ :=
    Finset.exists_subset_card_eq (s:=available) (min_le_right p available.card)
  have read : ∀ x ∈ batch, Ready S x := fun _ h => (Finset.mem_filter.mp (sub h)).2
  have bpos : 0 < batch.card := by rw [count]; exact lt_min hp positive
  have reduced : (S \ batch).card < S.card := by
    have e := Finset.card_sdiff_add_card_eq_card (s:=batch) (t:=S) (fun _ h => (read _ h).1)
    omega
  obtain ⟨t,tail⟩ := greedy_exists hp (S \ batch)
  refine ⟨t+1,.step (Finset.card_pos.mp bpos) (count ▸ min_le_left _ _) read ?_ tail⟩
  intro small y hy
  have same : batch = available := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [same]
  exact Finset.mem_filter.mpr ⟨hy.1,hy⟩
termination_by S.card

theorem work_law {p t : ℕ} {S : Finset V} (h : Schedule p S t) : S.card ≤ p*t := by
  induction h with
  | done => simp
  | @step S batch ticks count ready tail ih =>
    have sub : batch ⊆ S := fun _ h => (ready _ h).1
    have e := Finset.card_sdiff_add_card_eq_card sub
    have b := Finset.card_le_card sub
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem span_law {p t : ℕ} {S : Finset V} (h : Schedule p S t) : span S ≤ t := by
  induction h with
  | done => simp [span_empty]
  | step _ ready tail ih =>
    have h := span_drop_at_most_one ready
    omega

/-- Exercise 27.1-3 in integer form. This avoids rounding ambiguity in
`T_p ≤ (W-S)/p + S` for positive p. -/
theorem greedy_bound {p t : ℕ} {S : Finset V} (h : Greedy p S t) :
    p*t ≤ S.card + (p-1)*span S := by
  induction h with
  | done => simp [span_empty]
  | @step S batch ticks nonempty count ready takeAll tail ih =>
    have sub : batch ⊆ S := fun _ h => (ready _ h).1
    have e := Finset.card_sdiff_add_card_eq_card sub
    have b := Finset.card_le_card sub
    rw [Nat.mul_add,Nat.mul_one]
    by_cases full : batch.card = p
    · have hspan := Nat.mul_le_mul_left (p-1) (span_mono (Finset.sdiff_subset (s:=S) (t:=batch)))
      omega
    · have strict : batch.card < p := by omega
      have sn : S.Nonempty := nonempty.mono sub
      have cs := Nat.mul_le_mul_left (p-1) (span_drop_all_ready sn (takeAll strict))
      rw [Nat.mul_add,Nat.mul_one] at cs
      have pos := Finset.card_pos.mpr nonempty
      omega

theorem Greedy.toSchedule {p t : ℕ} {S : Finset V} (h : Greedy p S t) : Schedule p S t := by
  induction h with
  | done => exact .done
  | step _ count ready _ _ ih => exact .step count ready ih

theorem greedy_factor_two {p t optimum : ℕ} {S : Finset V} (hp : 0 < p)
    (h : Greedy p S t) (best : Schedule p S optimum) : t ≤ 2*optimum := by
  have work := work_law best
  have spanBound := Nat.mul_le_mul_left (p-1) (span_law best)
  have shrink := Nat.mul_le_mul_right optimum (by omega : p-1 ≤ p)
  have greedy := greedy_bound h
  have bound : p*t ≤ p*(2*optimum) := by
    rw [Nat.mul_comm 2 optimum, ← Nat.mul_assoc, Nat.mul_succ, Nat.mul_one]
    omega
  exact Nat.le_of_mul_le_mul_left bound hp

theorem greedy_slackness {p t k : ℕ} {S : Finset V} (h : Greedy p S t)
    (slack : k*(p*span S) ≤ S.card) :
    k*(p*t) ≤ (k+1)*S.card := by
  have bound : p*t ≤ S.card+p*span S :=
    (greedy_bound h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have scaled := Nat.mul_le_mul_left k bound
  rw [Nat.mul_add] at scaled
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- Karan's timings cannot all hold on an ideal greedy scheduler. -/
theorem karan_inconsistent (work span : ℕ) (span64 : span ≤ 10) (greedy10 : 10*42 ≤ work+9*span)
    (work4 : work ≤ 4*80) : False := by omega

end CLRS.Multithreaded
