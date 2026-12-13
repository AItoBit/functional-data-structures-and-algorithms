import ShortestPaths.DijkstraTree
import Mathlib.Data.Nat.Log

namespace CLRS.ShortestPaths.Dijkstra

/-- All settled vertices precede every remaining vertex in distance order. -/
def Watermark (q : List (Fin n)) (d : Distance n) : Prop :=
  ∀ x ∉ q, ∀ y ∈ q, d x ≤ d y

theorem fold_watermark (q : List (Fin n)) (a : WithTop ℤ) (es : List (Fin n × ℤ))
    (bounds : ∀ e ∈ es, 0 ≤ e.2)
    (d : Distance n) (lower : ∀ v ∈ q, a ≤ d v) :
    ∀ v ∈ q, a ≤ es.foldl (fun ds e => relax ds a e) d v := by
  induction es generalizing d with
  | nil => exact lower
  | cons edge edges ih =>
    apply ih (fun e he => bounds e (List.mem_cons_of_mem _ he))
    intro v hv
    by_cases h : v = edge.1
    · simp only [relax,if_pos h,le_min_iff]
      refine ⟨lower v hv,?_⟩
      have e : (0 : WithTop ℤ) ≤ (edge.2 : WithTop ℤ) := by
        exact_mod_cast bounds edge (List.mem_cons_self (a := edge))
      simpa only [add_zero] using add_le_add_left e a
    · simpa [relax,h] using lower v hv

theorem watermark_step {g : Adj n} (nn : Nonnegative g)
    {q rest : List (Fin n)} {p : Distance n} {u : Fin n}
    (watermark : Watermark q p) (e : pop p q = some (u,rest)) :
    Watermark rest (relaxRow g p u) := by
  obtain ⟨perm,least⟩ := pop_spec _ _ _ _ e
  have us : u ∈ q := perm.mem_iff.mpr List.mem_cons_self
  intro x xo v vi
  have low := fold_watermark rest (p u) (g u) (fun e he => nn _ _ _ he)
    p (fun y hy => least y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))) v vi
  apply (row_le g p u x).trans
  by_cases eq : x=u
  · subst x
    exact low
  · have xq : x ∉ q := fun hx => xo ((List.mem_cons.mp (perm.mem_iff.mp hx)).resolve_left eq)
    exact (watermark x xq u us).trans low

def Trace (g : Adj n) : ℕ → List (Fin n) → Certificate n → List (Fin n) × Certificate n
  | 0,q,p => (q,p)
  | k+1,q,p =>
    match pop p.dist q with
    | none => (q,p)
    | some (u,rest) => Trace g k rest (markedRow g (setRank p u (n-q.length)) u)

theorem trace_watermark (g : Adj n) (nn : Nonnegative g) (k : ℕ) (q : List (Fin n)) (p : Certificate n)
    (ok : Watermark q p.dist) : Watermark (Trace g k q p).1 (Trace g k q p).2.dist := by
  induction k generalizing q p with
  | zero => exact ok
  | succ k ih =>
    cases e : pop p.dist q with
    | none => simpa [Trace,e] using ok
    | some pair =>
      obtain ⟨u,rest⟩ := pair
      have m : Watermark rest (markedRow g (setRank p u (n-q.length)) u).dist := by
        rw [markedRow_refines]
        exact watermark_step nn ok e
      simpa only [Trace,e] using ih rest _ m

/-- Once a source has been settled, every finite queue key is at most W
above the current minimum. This is the invariant used to index the
W+1 circular buckets or the balanced dictionary of active keys. -/
theorem finite_key_window {g : Adj n} {s : Fin n} {q : List (Fin n)} {p : Certificate n}
    (hp : Parents g s q p) (hwm : Watermark q p.dist)
    (W : ℕ) (bounded : ∀ x y w, (y,w) ∈ g x → w ≤ (W : ℤ)) (sq : s ∉ q)
    {u : Fin n} {rest : List (Fin n)} (pick : pop p.dist q = some (u,rest))
    {a : ℤ} (ha : p.dist u = (a : WithTop ℤ))
    {v : Fin n} (vq : v ∈ q) {b : ℤ} (hb : p.dist v = (b : WithTop ℤ)) :
    a ≤ b ∧ b ≤ a+(W : ℤ) := by
  obtain ⟨perm,least⟩ := pop_spec _ _ _ _ pick
  have us : u ∈ q := perm.mem_iff.mpr List.mem_cons_self
  have lo := least v vq
  rw [ha,hb] at lo
  refine ⟨WithTop.coe_le_coe.mp lo,?_⟩
  have vt : p.dist v ≠ ⊤ := by simp [hb]
  obtain ⟨x,xq,w,he,ht⟩ := hp.witness v (fun h => sq (h ▸ vq)) vt
  obtain ⟨c,hc,eq⟩ := finite_add (ht.2.2.symm.trans hb)
  have xc := hwm x xq u us
  rw [hc,ha] at xc
  have cc := WithTop.coe_le_coe.mp xc
  have bw := bounded x v w he
  omega

theorem runTracked_final_ranks (g : Adj n) (k : ℕ) (q : List (Fin n)) (p : Certificate n)
    (inv : Ranked q p) (nd : q.Nodup) (len : q.length ≤ k) (sz : q.length ≤ n) :
    Ranked [] (runTracked g k q p) := by
  induction k generalizing q p with
  | zero =>
    have e : q = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst q
    exact inv
  | succ k ih =>
    cases e : pop p.dist q with
    | none =>
      simpa only [runTracked,e,(pop_none _ _).mp e] using inv
    | some a =>
      obtain ⟨u,rest⟩ := a
      have perm := (pop_spec _ _ _ _ e).1
      have nl := perm.length_eq
      simp only [List.length_cons] at nl
      have nr := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).2
      let fresh := setRank p u (n-q.length)
      have good := rank_settle inv nd sz perm
      have rank : (markedRow g fresh u).rank = fresh.rank :=
        markFold_rank (g u) u (fresh.dist u) fresh
      have step : Ranked rest (markedRow g fresh u) := by
        simpa only [Ranked,rank] using good
      simpa only [runTracked,e] using ih rest _ step nr (by omega) (by omega)

theorem parentWalk_weight_bound {g : Adj n} {s : Fin n} {p : Certificate n}
    (W : ℕ) (bounded : ∀ x y w, (y,w) ∈ g x → w ≤ (W : ℤ))
    {v : Fin n} {c : ℤ} (walk : ParentWalk g s p v c) :
    c ≤ (W : ℤ) * (p.rank v : ℤ) := by
  induction walk with
  | start => exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  | @step u v c w walk he tight ih =>
    have b := bounded u v w he
    have order : ((p.rank u : ℤ) + 1) ≤ (p.rank v : ℤ) := by
      have h := tight.2.1
      omega
    calc
      c+w ≤ (W : ℤ) * (p.rank u : ℤ) + (W : ℤ) := add_le_add ih b
      _ = (W : ℤ) * ((p.rank u : ℤ) + 1) := by rw [Int.mul_add,Int.mul_one]
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left order (Int.natCast_nonneg _)

/-- The finite shortest-path weights all fit in the cursor range
0 through W(n−1), including zero-weight graphs. -/
theorem bounded_weights_range (g : Adj n) (s v : Fin n) (nn : Nonnegative g)
    (W : ℕ) (bounded : ∀ x y w, (y,w) ∈ g x → w ≤ (W : ℤ))
    (c : ℤ) (output : dijkstra g s v = (c : WithTop ℤ)) :
    0 ≤ c ∧ c ≤ ((W*(n-1) : ℕ) : ℤ) := by
  let p := dijkstraTree g s
  have br : Ranked (List.finRange n) (blank s) := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro x h
    exact (h (List.mem_finRange x)).elim
  have r := runTracked_final_ranks g n (List.finRange n) (blank s) br
    (List.nodup_finRange _) (by simp) (by simp)
  have he : p.dist v = (c : WithTop ℤ) := by
    change (dijkstraTree g s).dist v = _
    rw [dijkstraTree_refines]
    exact output
  have walk := dijkstraTree_parentWalk g s v nn c he
  refine ⟨walk_nonneg nn walk.walk,?_⟩
  have rank_lt := r.2 v (by simp)
  have rank_le : (p.rank v : ℤ) ≤ ((n-1 : ℕ) : ℤ) := by
    change p.rank v < n - ([] : List (Fin n)).length at rank_lt
    simp at rank_lt
    omega
  rw [Int.natCast_mul]
  exact (parentWalk_weight_bound W bounded walk).trans
    (Int.mul_le_mul_of_nonneg_left rank_le (Int.natCast_nonneg _))

/-- An abstract balanced active-key dictionary incurs logarithmically many
probes in W+1, independently of the size of the vertex set. -/
theorem key_operation_budget (n m W deletes decreases : ℕ)
    (extract : deletes ≤ n) (decr : decreases ≤ m) :
    (deletes+decreases)*(Nat.log 2 (W+1)+1) ≤
      (n+m)*(Nat.log 2 (W+1)+1) :=
  Nat.mul_le_mul_right _ (Nat.add_le_add extract decr)

/-- For direct buckets the monotone cursor advances through the finite
distance range at most W(n−1) times. -/
theorem array_bucket_budget (n m W cursor extracts decreases : ℕ)
    (advance : cursor ≤ W*(n-1)) (ext : extracts ≤ n) (dec : decreases ≤ m) :
    cursor+extracts+decreases ≤ W*(n-1)+n+m := by omega

end CLRS.ShortestPaths.Dijkstra
