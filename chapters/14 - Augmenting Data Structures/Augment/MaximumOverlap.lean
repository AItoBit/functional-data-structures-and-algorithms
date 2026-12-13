import Augment.OverlapSummary
import Mathlib.Data.Prod.Lex

namespace CLRS.Augment.MaximumOverlap

structure Segment where
  lo : ℤ
  hi : ℤ
  valid : lo ≤ hi

abbrev Tagged := ℕ × Segment

/-- At coordinate x, starts have time 2x and ends have time 2x+1. The
second component distinguishes endpoints from different intervals. -/
abbrev Event := ℤ ×ₗ ℕ

def time (e : Event) : ℤ := (ofLex e).1

def start (s : Tagged) : Event := toLex (2*s.2.lo, s.1)

def finish (s : Tagged) : Event := toLex (2*s.2.hi+1, s.1)

def weight (e : Event) : ℤ := if time e % 2 = 0 then 1 else -1

def events : List Tagged → List Event
  | [] => []
  | s :: xs => start s :: finish s :: events xs

def covers (x : ℤ) (s : Tagged) : Bool := decide (s.2.lo ≤ x ∧ x ≤ s.2.hi)

def coverage (xs : List Tagged) (x : ℤ) : ℤ := (xs.countP (covers x) : ℤ)

def contribution (t : ℤ) (e : Event) : ℤ := if time e ≤ t then weight e else 0

def cutSum (l : List Event) (t : ℤ) : ℤ := (l.map (contribution t)).sum

theorem time_mono {a b : Event} (h : a ≤ b) : time a ≤ time b := by
  rcases Prod.Lex.le_iff.mp h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

theorem cutSum_append (xs ys : List Event) (t : ℤ) :
    cutSum (xs ++ ys) t = cutSum xs t + cutSum ys t := by
  simp [cutSum, List.map_append, List.sum_append]

theorem cutSum_cons (e : Event) (xs : List Event) (t : ℤ) :
    cutSum (e :: xs) t = contribution t e + cutSum xs t := rfl

theorem cutSum_permutation {xs ys : List Event} (h : xs.Perm ys) (t : ℤ) :
    cutSum xs t = cutSum ys t := (h.map _).sum_eq

private theorem pieces (s : Tagged) (x : ℤ) :
    contribution (2*x) (start s) + contribution (2*x) (finish s) =
      if covers x s then 1 else 0 := by
  obtain ⟨i,lo,hi,h⟩ := s
  simp only [contribution, start, finish, time, weight, ofLex_toLex, covers]
  split_ifs <;> simp_all <;> omega

theorem cutSum_events (xs : List Tagged) (x : ℤ) :
    cutSum (events xs) (2*x) = coverage xs x := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [events, cutSum_cons, cutSum_cons, ih, ← add_assoc, pieces]
    simp only [coverage, List.countP_cons]
    cases h : covers x s <;> simp [h, coverage, add_comm]

theorem coverage_eq_cutSum {xs : List Tagged} {l : List Event}
    (h : l.Perm (events xs)) (x : ℤ) : coverage xs x = cutSum l (2*x) := by
  rw [cutSum_permutation h, cutSum_events]

theorem sum_compare (f g : Event → ℤ) (xs : List Event)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem cutSum_full (xs : List Event) (t : ℤ) (h : ∀ a ∈ xs, time a ≤ t) :
    cutSum xs t = (xs.map weight).sum := by
  unfold cutSum
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun a ha => if_pos (h a ha)

theorem cutSum_zero (xs : List Event) (t : ℤ) (h : ∀ a ∈ xs, t < time a) :
    cutSum xs t = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [cutSum_cons, ih (fun a ha => h a (by simp [ha]))]
    simp [contribution, not_le.mpr (h a (by simp))]

/-- At an event's position in a sorted scan, the prefix signal is no larger
than the closed-interval count at that event's original coordinate. -/
theorem prefix_le_cutSum (pre post : List Event) (e : Event)
    (ord : (pre ++ e :: post).Pairwise (fun a b => time a ≤ time b)) :
    (pre.map weight).sum + weight e ≤ cutSum (pre ++ e :: post) (2*(time e / 2)) := by
  obtain ⟨_,suffix,cross⟩ := List.pairwise_append.mp ord
  have before : ∀ a ∈ pre, time a ≤ time e := fun a ha => cross a ha e (by simp)
  have after : ∀ a ∈ post, time e ≤ time a := (List.pairwise_cons.mp suffix).1
  have parity := Int.emod_add_ediv (time e) 2
  rw [cutSum_append, cutSum_cons]
  by_cases h : time e % 2 = 0
  · have cut : 2*(time e / 2) = time e := by omega
    rw [cut, cutSum_full pre (time e) before]
    simp only [contribution, le_refl, if_true]
    have nonneg : 0 ≤ cutSum post (time e) := by
      have hh := sum_compare (fun _ => 0) (contribution (time e)) post (by
        intro a ha
        by_cases ac : time a ≤ time e
        · have eq : time a = time e := le_antisymm ac (after a ha)
          simp [contribution, ac, weight, eq, h]
        · simp [contribution, ac])
      simpa [cutSum] using hh
    omega
  · have cut : 2*(time e / 2) = time e - 1 := by omega
    rw [cut, cutSum_zero post _ (by intro a ha; have := after a ha; omega)]
    have sub : (pre.map weight).sum ≤ cutSum pre (time e-1) := by
      apply sum_compare
      intro a ha
      by_cases ac : time a ≤ time e-1
      · simp [contribution, ac]
      · have ae : time a = time e := by have := before a ha; omega
        simp [contribution, ac, weight, ae, h, show ¬time e ≤ time e - 1 by omega]
    simp [contribution, weight, h]
    omega

/-- Every threshold either covers no event, or is realized by a nonempty
prefix of the sorted event scan. -/
theorem cutSum_is_score (l : List Event) (t : ℤ)
    (ord : l.Pairwise (fun a b => time a ≤ time b)) :
    cutSum l t = 0 ∨ ∃ p ∈ scores weight l, p.value = cutSum l t := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
    by_cases h : time a ≤ t
    · have value : cutSum (a :: xs) t = weight a + cutSum xs t := by
        simp [cutSum_cons, contribution, h]
      rw [value]
      rcases ih tail with hz | ⟨p,hp,hv⟩
      · rw [hz, add_zero]
        exact Or.inr ⟨⟨weight a,a⟩, by simp [scores], rfl⟩
      · exact Or.inr ⟨shift (weight a) p, by
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩), by simp [shift, hv]⟩
    · exact Or.inl (cutSum_zero _ _ (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact lt_of_not_ge h
        · exact (lt_of_not_ge h).trans_le (head b hb)))

def IsEndpoint (xs : List Tagged) (x : ℤ) : Prop :=
  ∃ s ∈ xs, x = s.2.lo ∨ x = s.2.hi

theorem event_endpoint {xs : List Tagged} {e : Event} (h : e ∈ events xs) :
    IsEndpoint xs (time e / 2) := by
  induction xs with
  | nil => simp [events] at h
  | cons a xs ih =>
    simp only [events, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · refine ⟨a, by simp, Or.inl ?_⟩
      change 2*a.2.lo / 2 = _
      omega
    · refine ⟨a, by simp, Or.inr ?_⟩
      change (2*a.2.hi+1) / 2 = _
      omega
    · obtain ⟨s,hs,eq⟩ := ih h
      exact ⟨s, by simp [hs], eq⟩

/-- For nonempty segment input, the cached peak supplies an endpoint whose
coverage is at least that of every point. The proof allows coincident starts,
coincident ends, and zero-length closed intervals. -/
theorem peak_endpoint {xs : List Tagged} {l : List Event} {s : Nonempty Event}
    (perm : l.Perm (events xs))
    (ord : l.Pairwise (fun a b => time a ≤ time b))
    (summary : summarize weight l = some s) :
    IsEndpoint xs (time s.peak.atKey / 2) ∧
      ∀ x : ℤ, coverage xs x ≤ coverage xs (time s.peak.atKey / 2) := by
  obtain ⟨_, hm, upper⟩ := summarize_sound weight l summary
  obtain ⟨pre,e,post,eq,hkey,hval⟩ := (prefix_scores weight l s.peak).mp hm
  have hpeak : s.peak.value ≤ coverage xs (time s.peak.atKey / 2) := by
    rw [hkey, coverage_eq_cutSum perm, eq, hval]
    exact prefix_le_cutSum pre post e (eq ▸ ord)
  have hend : s.peak.atKey ∈ events xs := by
    apply perm.mem_iff.mp
    rw [eq, hkey]
    simp
  refine ⟨event_endpoint hend, fun x => ?_⟩
  rcases cutSum_is_score l (2*x) ord with hz | ⟨p,hp,hv⟩
  · rw [coverage_eq_cutSum perm, hz]
    exact Int.ofNat_nonneg _
  · rw [coverage_eq_cutSum perm, ← hv]
    exact (upper p hp).trans hpeak

/-- A maximizing endpoint exists for every nonempty finite segment collection. -/
theorem maximizing_endpoint_exists (xs : List Tagged) (hn : xs ≠ []) :
    ∃ x : ℤ, IsEndpoint xs x ∧ ∀ y, coverage xs y ≤ coverage xs x := by
  let leTime : Event → Event → Bool := fun a b => decide (time a ≤ time b)
  let l := (events xs).mergeSort leTime
  have perm : l.Perm (events xs) := List.mergeSort_perm _ _
  have ordered : l.Pairwise (fun a b => time a ≤ time b) := by
    have tr (a b c : Event) : leTime a b = true → leTime b c = true → leTime a c = true := by
      simp only [leTime, decide_eq_true_eq]
      omega
    have tot (a b : Event) : (leTime a b || leTime b a) = true := by
      simp only [leTime, Bool.or_eq_true, decide_eq_true_eq]
      omega
    simpa only [leTime, decide_eq_true_eq] using List.sorted_mergeSort tr tot (events xs)
  cases eq : summarize weight l with
  | none =>
    have h := (summarize_none weight l).mp eq
    rw [h] at perm
    have hnil := perm.symm.eq_nil
    cases xs with
    | nil => exact (hn rfl).elim
    | cons a xs => simp [events] at hnil
  | some s => exact ⟨_, peak_endpoint perm ordered eq⟩

end CLRS.Augment.MaximumOverlap
