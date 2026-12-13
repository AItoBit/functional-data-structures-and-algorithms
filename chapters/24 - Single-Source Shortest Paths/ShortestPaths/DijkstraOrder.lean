import ShortestPaths.DijkstraVariants
import ShortestPaths.DijkstraBuckets
import ShortestPaths.DijkstraIndexed

namespace CLRS.ShortestPaths.Dijkstra

theorem orderOf_subset (g : Adj n) (k : ℕ) (q : List (Fin n)) (d : Distance n) :
    ∀ v ∈ orderOf g k q d, v ∈ q := by
  induction k generalizing q d with
  | zero => simp [orderOf]
  | succ k ih =>
    cases e : pop d q with
    | none => simp [orderOf,e]
    | some p =>
      obtain ⟨u,rest⟩ := p
      have perm := (pop_spec _ _ _ _ e).1
      intro v hv
      apply perm.mem_iff.mpr
      simp only [orderOf,e,List.mem_cons] at hv ⊢
      rcases hv with rfl | hv
      · exact .inl rfl
      · exact .inr (ih rest _ _ hv)

theorem run_le (g : Adj n) (k : ℕ) (q : List (Fin n)) (d : Distance n)
    (v : Fin n) : run g k q d v ≤ d v := by
  induction k generalizing q d with
  | zero => exact le_rfl
  | succ k ih =>
    cases e : pop d q with
    | none => simp [run,e]
    | some p =>
      obtain ⟨u,rest⟩ := p
      simpa only [run,e] using (ih rest _).trans (row_le g d u v)

theorem fold_floor (q : List (Fin n)) (a start : WithTop ℤ) (es : List (Fin n × ℤ))
    (bounds : ∀ e ∈ es, 0 ≤ e.2)
    (d : Distance n) (lower : ∀ v ∈ q, a ≤ d v) (src : a ≤ start) :
    ∀ v ∈ q, a ≤ es.foldl (fun ds e => relax ds start e) d v := by
  induction es generalizing d with
  | nil => exact lower
  | cons edge edges ih =>
    apply ih (fun e he => bounds e (List.mem_cons_of_mem _ he))
    intro v hv
    by_cases h : v = edge.1
    · simp only [relax,if_pos h,le_min_iff]
      refine ⟨lower v hv,src.trans ?_⟩
      have e : (0 : WithTop ℤ) ≤ (edge.2 : WithTop ℤ) := by
        exact_mod_cast bounds edge (List.mem_cons_self (a := edge))
      simpa only [add_zero] using add_le_add_left e start
    · simpa [relax,h] using lower v hv

theorem run_floor {g : Adj n} (nn : Nonnegative g)
    (vs : List (Fin n)) (a : WithTop ℤ) (k : ℕ) (q : List (Fin n)) (d : Distance n)
    (sub : ∀ v ∈ q, v ∈ vs) (floor : ∀ v ∈ vs, a ≤ d v) :
    ∀ v ∈ vs, a ≤ run g k q d v := by
  induction k generalizing q d with
  | zero => exact floor
  | succ k ih =>
    cases e : pop d q with
    | none => simpa only [run,e] using floor
    | some p =>
      obtain ⟨u,rest⟩ := p
      have perm := (pop_spec _ _ _ _ e).1
      have hu := sub u (perm.mem_iff.mpr List.mem_cons_self)
      have next := fold_floor vs a (d u) (g u) (fun e he => nn _ _ _ he) d floor (floor _ hu)
      simp only [run,e]
      exact ih rest _ (fun v hv => sub v (perm.mem_iff.mpr (List.mem_cons_of_mem _ hv))) next

theorem final_order_sorted {g : Adj n} (nn : Nonnegative g)
    (k : ℕ) (q : List (Fin n)) (d : Distance n) :
    (orderOf g k q d).Pairwise (fun a b => run g k q d a ≤ run g k q d b) := by
  induction k generalizing q d with
  | zero => simp [orderOf]
  | succ k ih =>
    cases e : pop d q with
    | none => simp [orderOf,e]
    | some p =>
      obtain ⟨u,rest⟩ := p
      obtain ⟨perm,least⟩ := pop_spec _ _ _ _ e
      let d' := relaxRow g d u
      simp only [orderOf,run,e,List.pairwise_cons]
      refine ⟨?_,ih rest d'⟩
      intro v hv
      have vr := orderOf_subset g k rest d' v hv
      have below : run g k rest d' u ≤ d u :=
        (run_le g k rest d' u).trans (row_le g d u u)
      have floor := fold_watermark rest (d u) (g u) (fun e he => nn _ _ _ he)
        d (fun y hy => least y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy)))
      exact below.trans (run_floor nn rest _ k rest d' (fun _ x => x) floor _ vr)

theorem indexed_orderOf (g : Adj n) (k : ℕ) (q : List (Fin n)) (d : DistTable n) :
    (runIndexed g k q d).order = orderOf g k q d.get := by
  induction k generalizing q d with
  | zero => rfl
  | succ k ih =>
    cases e : pop d.get q with
    | none => simp [runIndexed,orderOf,e]
    | some p =>
      obtain ⟨u,rest⟩ := p
      simp only [runIndexed,orderOf,e,ih,rowIndexed_refines]

/-- Any order that visits original vertices by growing subdivision
distance agrees with Dijkstra when original distances are distinct. -/
theorem order_unique {n : ℕ} (d : Distance n) (injective : Function.Injective d)
    {xs ys : List (Fin n)} (same : xs.Perm ys)
    (left : xs.Pairwise (fun a b => d a ≤ d b))
    (right : ys.Pairwise (fun a b => d a ≤ d b)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.perm_nil.mp same.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have xmem : x ∈ y::ys := same.mem_iff.mp List.mem_cons_self
      have ymem : y ∈ x::xs := same.mem_iff.mpr List.mem_cons_self
      by_cases e : x = y
      · subst y
        exact congrArg (x :: ·) (ih (List.Perm.cons_inv same) left.tail right.tail)
      · have xy : d x ≤ d y := (List.pairwise_cons.mp left).1 y
          ((List.mem_cons.mp ymem).resolve_left (Ne.symm e))
        have yx : d y ≤ d x := (List.pairwise_cons.mp right).1 x
          ((List.mem_cons.mp xmem).resolve_left e)
        exact (e (injective (le_antisymm xy yx))).elim

end CLRS.ShortestPaths.Dijkstra
