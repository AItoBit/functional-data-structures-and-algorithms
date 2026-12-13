import ShortestPaths.BellmanCycles
import Mathlib.Data.List.Sort

namespace CLRS.ShortestPaths.Bellman

def forward (e : Arc n) : Bool := decide (e.src < e.dst)

def yenKey (e : Arc n) : ℕ :=
  if forward e then e.src.val else 2*n - e.src.val

def yenOrder (es : List (Arc n)) : List (Arc n) :=
  es.mergeSort fun a b => decide (yenKey a ≤ yenKey b)

theorem yenOrder_perm (es : List (Arc n)) : (yenOrder es).Perm es :=
  List.mergeSort_perm _ _

theorem yenOrder_sorted (es : List (Arc n)) :
    (yenOrder es).Pairwise (fun a b => yenKey a ≤ yenKey b) := by
  let r : Arc n → Arc n → Prop := fun a b => yenKey a ≤ yenKey b
  letI : IsTotal (Arc n) r := ⟨fun a b => Nat.le_total _ _⟩
  letI : IsTrans (Arc n) r := ⟨fun a b c ab bc => Nat.le_trans ab bc⟩
  exact List.sorted_mergeSort' (r:=r) es

/-- Sorting by this key scans forward arcs in ascending vertex order,
then backward arcs in descending vertex order. -/
theorem forward_acyclic_step {e : Arc n} (h : forward e = true) : e.src < e.dst :=
  of_decide_eq_true h

theorem backward_acyclic_step {e : Arc n} (h : forward e = false) (loop : e.src ≠ e.dst) :
    e.dst < e.src := by
  have q : ¬ e.src < e.dst := by simpa [forward] using h
  exact lt_of_le_of_ne (le_of_not_gt q) (Ne.symm loop)

theorem yenKey_lt_legs {e f : Arc n} (leg : e.dst = f.src)
    (el : e.src ≠ e.dst) (turn : forward e = true ∨ forward f = false) :
    yenKey e < yenKey f := by
  by_cases a : forward e = true
  · have ae : e.src.val < e.dst.val := forward_acyclic_step a
    by_cases b : forward f = true
    · simp [yenKey,a,b]
      simpa [leg] using ae
    · have bf : f.src.val < n := f.src.isLt
      have be : e.src.val < n := e.src.isLt
      simp [yenKey,a,b]
      omega
  · have b := turn.resolve_left a
    have egt : e.dst.val < e.src.val := backward_acyclic_step (Bool.eq_false_iff.mpr a) el
    have eq : e.dst.val = f.src.val := congrArg Fin.val leg
    have be := e.src.isLt
    simp only [yenKey,a,b,if_true,if_false,Bool.false_eq_true]
    omega

inductive EdgePath (es : List (Arc n)) : Fin n → Fin n → List (Arc n) → ℤ → List (Fin n) → Prop
  | zero (x : Fin n) : EdgePath es x x [] 0 [x]
  | step {e : Arc n} : e ∈ es → EdgePath es e.dst y xs c vs →
      EdgePath es e.src y (e::xs) (e.weight+c) (e.src::vs)

theorem Trail.edgePath {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)} {c : ℤ}
    (p : Trail es x y vs c) : ∃ xs, EdgePath es x y xs c vs := by
  induction p with
  | zero => exact ⟨[],.zero _⟩
  | @step e y vs c mem tail ih => obtain ⟨xs,w⟩ := ih; exact ⟨e::xs, .step mem w⟩

theorem EdgePath.mem {es : List (Arc n)} {x y : Fin n} {xs : List (Arc n)}
    {c : ℤ} {vs : List (Fin n)} (p : EdgePath es x y xs c vs) :
    ∀ a ∈ xs, a ∈ es := by
  induction p with
  | zero => simp
  | step mem _ ih =>
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun h => h.symm ▸ mem) (ih _)

theorem EdgePath.length_eq {es : List (Arc n)} {x y : Fin n} {xs : List (Arc n)}
    {c : ℤ} {vs : List (Fin n)} (p : EdgePath es x y xs c vs) :
    vs.length = xs.length+1 := by
  induction p with
  | zero => rfl
  | step _ _ ih => simp [ih]

theorem pass_append (as bs : List (Arc n)) (d : Labels n) :
    pass (as++bs) d = pass bs (pass as d) := List.foldl_append

theorem relax_monotone {d₁ d₂ : Labels n}
    (h : ∀ v c, Upper (d₁ v) c → Upper (d₂ v) c) (e : Arc n) :
    ∀ v c, Upper (relax d₁ e v) c → Upper (relax d₂ e v) c := by
  intro v c
  by_cases eq : v = e.dst
  · rw [relax,if_pos eq,relax,if_pos eq,upper_best,upper_best]
    rintro (a | b)
    · exact .inl (h _ _ a)
    · cases z : d₁ e.src with
      | none => simp [extend,z] at b
      | some x =>
        have xc : x+e.weight ≤ c := by simpa [extend,z] using b
        obtain ⟨y,ye,yx⟩ := h e.src x (by simp [z])
        exact .inr (by simp [extend,ye]; omega)
  · simpa [relax,eq] using h v c

theorem pass_monotone (es : List (Arc n)) {d₁ d₂ : Labels n}
    (h : ∀ v c, Upper (d₁ v) c → Upper (d₂ v) c) :
    ∀ v c, Upper (pass es d₁ v) c → Upper (pass es d₂ v) c := by
  induction es generalizing d₁ d₂ with
  | nil => exact h
  | cons e es ih => exact ih (relax_monotone h e)

theorem sublist_pass_upper {as bs : List (Arc n)} (sub : as.Sublist bs) (d : Labels n)
    (v : Fin n) (c : ℤ) (h : Upper (pass as d v) c) : Upper (pass bs d v) c := by
  induction sub generalizing d with
  | slnil => exact h
  | @cons as bs a sub ih =>
    exact ih (relax d a) (pass_monotone as (fun z k q => relax_upper d a z k q) _ _ h)
  | cons₂ a sub ih => exact ih (relax d a) h

theorem EdgePath.pass_path {es : List (Arc n)} {x y : Fin n} {xs : List (Arc n)}
    {c : ℤ} {vs : List (Fin n)} (p : EdgePath es x y xs c vs) (d : Labels n) (a : ℤ)
    (h : Upper (d x) a) : Upper (pass xs d y) (a+c) := by
  induction p generalizing d a with
  | zero => simpa [pass] using h
  | @step y xs c vs e mem t ih =>
    have u : Upper (relax d e e.dst) (a+e.weight) := by
      rw [relax,if_pos rfl]
      exact (upper_best _ _ _).mpr (.inr ((upper_extend _ _ _).mpr h))
    simpa [Int.add_assoc] using ih (relax d e) (a+e.weight) u

def afterKey (es : List (Arc n)) (k : ℕ) :=
  es.filter (fun a => decide (k < yenKey a))

/-- If an edge occurs in a sorted scan, all edges with strictly larger
keys occur after it. -/
theorem later_sublist {es : List (Arc n)} {e : Arc n}
    (ord : es.Pairwise (fun a b => yenKey a ≤ yenKey b)) (em : e ∈ es) :
    (e :: afterKey es (yenKey e)).Sublist es := by
  induction es with
  | nil => simp at em
  | cons a es ih =>
    obtain ⟨least,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp em with rfl | m
    · simp [afterKey]
    · have h : ¬ yenKey e < yenKey a := Nat.not_lt_of_ge (least e m)
      simpa [afterKey,h] using (ih tail m).cons a

theorem later_of_later {es : List (Arc n)} {e : Arc n} {k : ℕ}
    (ord : es.Pairwise (fun a b => yenKey a ≤ yenKey b)) (mem : e ∈ es) (key : k < yenKey e) :
    (e :: afterKey es (yenKey e)).Sublist (afterKey es k) := by
  have p := (later_sublist ord mem).filter (fun a => decide (k < yenKey a))
  have eq : (afterKey es (yenKey e)).filter (fun a => decide (k < yenKey a)) =
      afterKey es (yenKey e) := by
    apply List.filter_eq_self.mpr
    intro b hb
    have le : yenKey e < yenKey b := of_decide_eq_true (List.mem_filter.mp hb).2
    exact decide_eq_true (key.trans le)
  simpa only [List.filter_cons,decide_eq_true key,if_true,eq] using p

def repeated (es : List (Arc n)) (k : ℕ) : List (Arc n) :=
  (List.replicate k es).flatten

theorem repeated_succ (es : List (Arc n)) (k : ℕ) :
    repeated es (k+1) = es ++ repeated es k := by simp [repeated,List.replicate_succ]

theorem repeated_pass (es : List (Arc n)) (s : Fin n) (k : ℕ) :
    pass (repeated es k) (initial s) = labels es s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : repeated es (k+1) = repeated es k ++ es := by
      unfold repeated
      rw [List.replicate_succ',List.flatten_append]
      simp
    rw [e,pass_append,ih]
    rfl

/-- A new scan is needed exactly when the next relaxation cannot be
placed later than the previous relaxation in the sorted scan. -/
def cuts (prev : Arc n) : List (Arc n) → ℕ
  | [] => 0
  | x::xs => (if yenKey prev < yenKey x then 0 else 1) + cuts x xs

def passes : List (Arc n) → ℕ
  | [] => 0
  | x::xs => cuts x xs+1

theorem scheduleFrom (es : List (Arc n)) (ord : es.Pairwise (fun a b => yenKey a ≤ yenKey b))
    (prev : Arc n) (xs : List (Arc n)) (mem : ∀ a ∈ xs, a ∈ es) :
    xs.Sublist (afterKey es (yenKey prev) ++ repeated es (cuts prev xs)) := by
  induction xs generalizing prev with
  | nil => exact List.nil_sublist _
  | cons x xs ih =>
    have xm := mem x (by simp)
    have nxt := ih x (fun a h => mem a (by simp [h]))
    by_cases q : yenKey prev < yenKey x
    · have h := (later_of_later ord xm q).append (List.Sublist.refl (repeated es (cuts x xs)))
      have e := (nxt.cons_cons x).trans (by simpa using h)
      simpa [cuts,q] using e
    · have h := (later_sublist ord xm).append (List.Sublist.refl (repeated es (cuts x xs)))
      have e : (x::xs).Sublist (es ++ repeated es (cuts x xs)) :=
        (nxt.cons_cons x).trans (by simpa using h)
      rw [cuts,if_neg q,Nat.one_add,repeated_succ]
      exact e.trans (List.sublist_append_right _ _)

theorem schedule (es xs : List (Arc n)) (ord : es.Pairwise (fun a b => yenKey a ≤ yenKey b))
    (mem : ∀ a ∈ xs, a ∈ es) : xs.Sublist (repeated es (passes xs)) := by
  cases xs with
  | nil => exact List.nil_sublist _
  | cons e xs =>
    have nxt := scheduleFrom es ord e xs (fun a h => mem a (by simp [h]))
    have h := (later_sublist ord (mem e (by simp))).append (List.Sublist.refl (repeated es (cuts e xs)))
    rw [passes,repeated_succ]
    exact (nxt.cons_cons e).trans (by simpa using h)

def backwardToken (e : Arc n) : ℕ := if forward e then 0 else 1

/-- Only backward-to-forward turns may consume a new scan. Charging
these turns two units uses one unit per edge plus the backward token. -/
theorem EdgePath.cuts_bound {es : List (Arc n)} {x y : Fin n} {xs : List (Arc n)}
    {c : ℤ} {vs : List (Fin n)} (p : EdgePath es x y xs c vs)
    (loops : ∀ a ∈ es, a.src ≠ a.dst) (prev : Arc n) (join : prev.dst = x)
    (pl : prev.src ≠ prev.dst) :
    2*cuts prev xs + backwardToken (xs.getLastD prev) ≤ xs.length + backwardToken prev := by
  induction p generalizing prev with
  | zero => simp [cuts]
  | @step y xs c vs e mem t ih =>
    have later := ih e rfl (loops e mem)
    have eLast : (e::xs).getLastD prev = xs.getLastD e := List.getLastD_cons
    rw [eLast,cuts,List.length_cons,Nat.mul_add]
    by_cases aa : forward prev = true
    · have incr := yenKey_lt_legs join pl (.inl aa)
      have prev0 : backwardToken prev = 0 := by simp [backwardToken,aa]
      have next1 : backwardToken e ≤ 1 := by unfold backwardToken; split <;> omega
      rw [if_pos incr,prev0]
      omega
    · by_cases bb : forward e = true
      · have nt : backwardToken prev = 1 := by simp [backwardToken,aa]
        have ne : backwardToken e = 0 := by simp [backwardToken,bb]
        rw [nt]
        rw [ne] at later
        split <;> omega
      · have incr := yenKey_lt_legs join pl (.inr (Bool.eq_false_iff.mpr bb))
        have prev1 : backwardToken prev = 1 := by simp [backwardToken,aa]
        have next1 : backwardToken e = 1 := by simp [backwardToken,bb]
        rw [if_pos incr,prev1]
        rw [next1] at later
        omega

theorem EdgePath.passes_bound {es : List (Arc n)} {x y : Fin n} {xs : List (Arc n)}
    {c : ℤ} {vs : List (Fin n)} (p : EdgePath es x y xs c vs)
    (loops : ∀ a ∈ es, a.src ≠ a.dst) (nd : vs.Nodup) :
    passes xs ≤ (n+1)/2 := by
  cases p with
  | zero => simp [passes]
  | @step y xs c vs e mem tail =>
    have h := tail.cuts_bound loops e rfl (loops e mem)
    have hlen := tail.length_eq
    have le := simple_bound (e.src::vs) nd
    have hi : backwardToken e ≤ 1 := by unfold backwardToken; split <;> omega
    simp only [List.length_cons] at le
    change cuts e xs + 1 ≤ (n+1)/2
    omega

theorem more_passes (es : List (Arc n)) (s v : Fin n) (a : ℤ) {k m : ℕ}
    (b : k ≤ m) (q : Upper (labels es s k v) a) : Upper (labels es s m v) a := by
  induction m with
  | zero =>
    have eq : k = 0 := by omega
    simpa [eq] using q
  | succ m ih =>
    by_cases e : k = m+1
    · simpa [e] using q
    · exact pass_upper es _ _ _ (ih (by omega))

def yenLabels (es : List (Arc n)) (s : Fin n) : Labels n :=
  labels (yenOrder es) s ((n+1)/2)

theorem yen_sound (es : List (Arc n)) (s : Fin n) : Sound es s (yenLabels es s) := by
  have p := yenOrder_perm es
  unfold yenLabels
  induction (n+1)/2 with
  | zero => exact init_sound es s
  | succ k ih => exact fold_sound (fun a ha => (p.mem_iff).mp ha) ih

theorem yen_lower (es : List (Arc n)) (s v : Fin n)
    (loops : ∀ a ∈ es, a.src ≠ a.dst) (safe : NoNegative es s)
    {c : ℤ} {k : ℕ} (p : Walk es s v c k) : Upper (yenLabels es s v) c := by
  obtain ⟨vs,t⟩ := p.trail
  obtain ⟨zs,d,q,nd,dc⟩ := t.shorten safe ⟨0,0,.zero⟩
  obtain ⟨xs,edges⟩ := q.edgePath
  have inPass := schedule (yenOrder es) xs (yenOrder_sorted es)
    (fun a ha => (yenOrder_perm es).mem_iff.mpr (edges.mem a ha))
  have produces := edges.pass_path (initial s) 0 (by simp [initial])
  have bounded := sublist_pass_upper inPass (initial s) v d (by simpa using produces)
  rw [repeated_pass] at bounded
  obtain ⟨z,ze,zd⟩ := more_passes (yenOrder es) s v d (edges.passes_bound loops nd) bounded
  exact ⟨z,ze,zd.trans dc⟩

/-- Yen's two ordered sweeps attain every finite optimum in
ceil(n/2) scans; unreachable vertices retain the infinite label. -/
theorem yen_exact (es : List (Arc n)) (s v : Fin n)
    (loops : ∀ a ∈ es, a.src ≠ a.dst) (safe : NoNegative es s) :
    (∀ a, yenLabels es s v = some a →
      (∃ k, Walk es s v a k) ∧ (∀ b k, Walk es s v b k → a ≤ b)) ∧
    (yenLabels es s v = none ↔ ¬ (∃ a k, Walk es s v a k)) := by
  have sound := yen_sound es s
  refine ⟨?_,?_⟩
  · intro a ha
    exact ⟨sound _ _ ha,fun b k p => by simpa [ha] using yen_lower es s v loops safe p⟩
  · constructor
    · rintro e ⟨c,k,p⟩
      have q := yen_lower es s v loops safe p
      simp [e] at q
    · intro h
      cases eq : yenLabels es s v with
      | none => rfl
      | some a =>
        obtain ⟨j,p⟩ := sound _ _ eq
        exact (h ⟨a,j,p⟩).elim

end CLRS.ShortestPaths.Bellman
