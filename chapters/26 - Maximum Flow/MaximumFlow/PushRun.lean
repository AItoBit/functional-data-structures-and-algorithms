import MaximumFlow.Push
import MaximumFlow.AugmentPath

namespace CLRS.MaximumFlow.Push

open scoped BigOperators

theorem net_eq_neg_excess (f : Matrix n) (u : Vertices n) : net f u = -excess f u := by
  unfold net excess
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  omega

theorem length_simple {s : Vertices n} {xs : List (Vertices n)}
    (nd : (s::xs).Nodup) : xs.length + 1 ≤ n := by
  have q := Finset.card_le_card (Finset.subset_univ (s::xs).toFinset)
  rw [List.toFinset_card_of_nodup nd,Finset.card_univ] at q
  simpa using q

theorem height_path {c : Matrix n} {s t : Vertices n} {x : State n}
    (h : heights c s t x) (u : Vertices n) (xs : List (Vertices n))
    (path : ∀ a b, (a,b) ∈ pathArcs u xs → 0 < residual c x.flow a b) :
    x.height u ≤ x.height (pathEnd u xs) + xs.length := by
  induction xs generalizing u with
  | nil => simp [pathEnd]
  | cons v xs ih =>
    have head := h.2.2 u v (path _ _ (by simp [pathArcs]))
    have tail := ih v (fun a b ha => path _ _ (by simp [pathArcs,ha]))
    simp only [pathEnd,List.length_cons]
    omega

theorem residual_separated {c : Matrix n} {s t : Vertices n} {x : State n}
    (h : heights c s t x) :
    ¬ ResidualReach (fun a b => 0 < residual c x.flow a b) s t := by
  intro reachable
  obtain ⟨xs,he,nd,arcs⟩ := reach_to_simple reachable
  have hp := height_path h s xs arcs
  have len := length_simple nd
  rw [h.1,he,h.2.1,zero_add] at hp
  omega

noncomputable def reachSet (c : Matrix n) (x : State n) (a : Vertices n) : Finset (Vertices n) := by
  classical
  exact Finset.univ.filter (ResidualReach (fun u v => 0 < residual c x.flow u v) a)

@[simp] theorem mem_reachSet {c : Matrix n} {x : State n} {a b : Vertices n} :
    b ∈ reachSet c x a ↔ ResidualReach (fun u v => 0 < residual c x.flow u v) a b := by
  classical
  simp [reachSet]

theorem closed_faces {c : Matrix n} {x : State n} {s root a b : Vertices n}
    (pf : preflow c x.flow s) (ha : a ∈ reachSet c x root) (hb : b ∉ reachSet c x root) :
    x.flow a b = c a b ∧ x.flow b a = 0 := by
  have r : ¬ 0 < residual c x.flow a b := by
    intro edge
    apply hb
    exact mem_reachSet.mpr ((mem_reachSet.mp ha).append (.prepend edge (.refl b)))
  have cap := pf.2.1 a b
  have nonneg := pf.1 b a
  unfold residual at r
  exact ⟨by omega,by omega⟩

theorem active_reaches_source {c : Matrix n} {s t u : Vertices n} {x : State n}
    (pf : preflow c x.flow s) (hu : active s t x u) :
    ResidualReach (fun a b => 0 < residual c x.flow a b) u s := by
  classical
  by_contra no
  let S := reachSet c x u
  have uS : u ∈ S := mem_reachSet.mpr (.refl u)
  have noS : s ∉ S := fun hs => no (mem_reachSet.mp hs)
  have cut_nonneg : 0 ≤ cutFlow x.flow S := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    have q := (closed_faces (root := u) pf ha (Finset.mem_sdiff.mp hb).2).2
    rw [q,sub_zero]
    exact pf.1 a b
  have strictlyNegative : (∑ a ∈ S, net x.flow a) < 0 := by
    have total : (∑ a ∈ S.erase u, net x.flow a) ≤ 0 := by
      apply Finset.sum_nonpos
      intro a ha
      rw [net_eq_neg_excess]
      exact neg_nonpos.mpr (pf.2.2 a (fun h => noS (h ▸ Finset.mem_of_mem_erase ha)))
    have eq := Finset.sum_erase_add (f := net x.flow) S uS
    rw [net_eq_neg_excess] at eq
    have pos := hu.2.2
    omega
  rw [cutFlow_eq] at cut_nonneg
  exact (not_lt_of_ge cut_nonneg) strictlyNegative

theorem active_height_bound {c : Matrix n} {s t u : Vertices n} {x : State n}
    (ok : Valid c s t x) (hu : active s t x u) : x.height u + 1 ≤ 2*n := by
  obtain ⟨xs,he,nd,arcs⟩ := reach_to_simple (active_reaches_source ok.1 hu)
  have h := height_path ok.2 u xs arcs
  have len := length_simple nd
  rw [he,ok.2.1] at h
  omega

theorem inactive_maximum {c : Matrix n} {s t : Vertices n} {x : State n}
    (ok : Valid c s t x) (done : ∀ u, ¬ active s t x u) :
    Maximum c x.flow s t := by
  have feasible : Feasible c x.flow s t :=
    ⟨ok.1.1, ok.1.2.1, fun u ns nt => by
      rw [net_eq_neg_excess]
      have nonpos : ¬ 0 < excess x.flow u := fun h => done u ⟨ns,nt,h⟩
      have nonneg := ok.1.2.2 u ns
      change 0 ≤ excess x.flow u at nonneg
      omega⟩
  let S := reachSet c x s
  have hs : s ∈ S := mem_reachSet.mpr (.refl s)
  have ht : t ∉ S := (residual_separated ok.2) ∘ mem_reachSet.mp
  exact (saturated_certificate feasible hs ht
    (fun _ ha _ hb => (closed_faces ok.1 ha hb).1)
    (fun _ ha _ hb => (closed_faces ok.1 ha hb).2)).2.1

def next (c : Matrix n) (x : State n) (u : Vertices n) : State n :=
  match (List.finRange n).find? (fun v => decide (admissible c x u v)) with
  | none => relabel c x u
  | some v => push c x u v

theorem next_valid {c : Matrix n} {s t : Vertices n} {x : State n} {u : Vertices n}
    (ok : Valid c s t x) (hu : active s t x u) : Valid c s t (next c x u) := by
  unfold next
  split
  · rename_i e
    refine (relabel_valid ok hu ?_).1
    intro v r
    have no := List.find?_eq_none.mp e v (List.mem_finRange v)
    have h := ok.2.2.2 u v r
    by_contra! p
    have eq : x.height u = x.height v+1 := by omega
    exact no (decide_eq_true (show admissible c x u v from ⟨r,eq⟩))
  · rename_i v e
    have h : decide (admissible c x u v) = true := List.find?_some (p := fun w => decide (admissible c x u w)) e
    exact push_valid ok hu (of_decide_eq_true h)

def step (c : Matrix n) (s t : Vertices n) (x : State n) : Option (State n) :=
  ((List.finRange n).find? (fun u => decide (active s t x u))).map (next c x)

theorem step_valid {c : Matrix n} {s t : Vertices n} {x y : State n}
    (ok : Valid c s t x) (h : step c s t x = some y) : Valid c s t y := by
  unfold step at h
  cases e : (List.finRange n).find? (fun u => decide (active s t x u)) with
  | none => simp [e] at h
  | some u =>
    simp [e] at h
    subst y
    have h : decide (active s t x u) = true := List.find?_some (p := fun w => decide (active s t x w)) e
    exact next_valid ok (of_decide_eq_true h)

theorem step_none {c : Matrix n} {s t : Vertices n} {x : State n}
    (h : step c s t x = none) : ∀ u, ¬ active s t x u := by
  unfold step at h
  simp only [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact fun u hu => h u (List.mem_finRange _) (decide_eq_true hu)

/-- A fuel-bounded implementation returns a flow only on normal
termination. It never presents an unfinished preflow as a maximum flow. -/
def run (c : Matrix n) (s t : Vertices n) : ℕ → State n → Option (State n)
  | 0, x => if (step c s t x).isNone then some x else none
  | k+1, x =>
    match step c s t x with
    | none => some x
    | some y => run c s t k y

theorem run_correct {c : Matrix n} {s t : Vertices n} {k : ℕ} {x y : State n}
    (ok : Valid c s t x) (h : run c s t k x = some y) :
    Maximum c y.flow s t := by
  induction k generalizing x y with
  | zero =>
    simp only [run] at h
    split at h
    · rename_i e
      have no : step c s t x = none := Option.isNone_iff_eq_none.mp e
      have eq := Option.some.inj h
      subst y
      exact inactive_maximum ok (step_none no)
    · contradiction
  | succ k ih =>
    simp only [run] at h
    split at h
    · rename_i no
      have eq := Option.some.inj h
      subst y
      exact inactive_maximum ok (step_none no)
    · rename_i z e
      exact ih (step_valid ok e) h

def generic (c : Matrix n) (s t : Vertices n) (k : ℕ) : Option (State n) :=
  run c s t k (initial c s)

theorem generic_correct {c : Matrix n} {s t : Vertices n} {k : ℕ} {y : State n}
    (ne : s ≠ t) (cap : ∀ u v, 0 ≤ c u v)
    (h : generic c s t k = some y) : Maximum c y.flow s t :=
  run_correct (initial_valid c s t ne cap) h

end CLRS.MaximumFlow.Push
