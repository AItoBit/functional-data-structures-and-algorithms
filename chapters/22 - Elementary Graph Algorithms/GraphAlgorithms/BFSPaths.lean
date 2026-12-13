import GraphAlgorithms.BFS

namespace CLRS.GraphAlgorithms.BFS

/-- Select the first eligible predecessor in the preceding FIFO layer. -/
def parent (g : Adj n) (s v : Fin n) : Option (Fin n) :=
  match distance g s v with
  | some (d+1) => ((stage g s d).active).find? fun u => decide (v ∈ g u)
  | _ => none

theorem parent_exists (g : Adj n) (s v : Fin n) (d : ℕ)
    (e : distance g s v = some (d+1)) : ∃ u, parent g s v = some u := by
  have act := (active_iff g s v (d+1)).mpr ((distance_iff g s v _).mp e)
  obtain ⟨⟨u,hu,huv⟩,_⟩ := (mem_nextLayer g _ _).mp act
  unfold parent
  rw [e]
  cases h : ((stage g s d).active).find? (fun u => decide (v ∈ g u)) with
  | none => exact ((List.find?_eq_none.mp h u hu) (by simp [Edge] at huv; simp [huv])).elim
  | some w => exact ⟨w,by simpa using h⟩

theorem parent_layer (g : Adj n) (s u v : Fin n) (d : ℕ)
    (dist : distance g s v = some (d+1)) (h : parent g s v = some u) :
    Edge g u v ∧ distance g s u = some d := by
  simp only [parent,dist] at h
  have eu := List.find?_some h
  exact ⟨(by unfold Edge; exact of_decide_eq_true eu),
    (distance_iff g s u d).mpr ((active_iff g s u d).mp (List.mem_of_find?_eq_some h))⟩

theorem parent_correct (g : Adj n) (s u v : Fin n) (h : parent g s v = some u) :
    Edge g u v ∧ ∃ d, distance g s u = some d ∧ distance g s v = some (d+1) := by
  cases h' : distance g s v with
  | none => simp [parent,h'] at h
  | some d =>
    cases d with
    | zero => simp [parent,h'] at h
    | succ d =>
      have a := parent_layer g s u v d h' h
      exact ⟨a.1,d,a.2,rfl⟩

theorem no_parent (g : Adj n) (s v : Fin n) :
    parent g s v = none ↔ v = s ∨ distance g s v = none := by
  have src : distance g s s = some 0 :=
    (distance_iff g s s 0).mpr ⟨.start,fun j a => (Nat.not_lt_zero j a).elim⟩
  constructor
  · intro h
    cases e : distance g s v with
    | none => exact .inr rfl
    | some d =>
      cases d with
      | zero =>
        have w := (distance_sound g s v 0 e).1
        cases w
        exact .inl rfl
      | succ d =>
        obtain ⟨u,hu⟩ := parent_exists g s v d e
        rw [h] at hu
        contradiction
  · rintro (rfl | h)
    · simp [parent,src]
    · simp [parent,h]

/-- Path vertices after the source, in source-to-target order. -/
def route (g : Adj n) (s : Fin n) : ℕ → Fin n → Option (List (Fin n))
  | 0, v => if s = v then some [] else none
  | d+1, v => do
    let u ← parent g s v
    let path ← route g s d u
    some (path ++ [v])

def shortestPath (g : Adj n) (s v : Fin n) : Option (List (Fin n)) := do
  let d ← distance g s v
  let path ← route g s d v
  some (s :: path)

inductive Path (g : Adj n) (s : Fin n) : Fin n → List (Fin n) → Prop
  | start : Path g s s []
  | step {u v vs} : Path g s u vs → Edge g u v → Path g s v (vs ++ [v])

theorem path_walk {g : Adj n} {s v : Fin n} {xs : List (Fin n)} (h : Path g s v xs) :
    Walk g s v xs.length := by
  induction h with
  | start => exact .start
  | step hp edge ih => simpa using ih.step edge

theorem route_correct (g : Adj n) (s v : Fin n) (d : ℕ) (e : distance g s v = some d) :
    ∃ vs, route g s d v = some vs ∧ Path g s v vs ∧ vs.length = d := by
  induction d generalizing v with
  | zero =>
    have w := (distance_sound g s v 0 e).1
    cases w
    exact ⟨[],by simp [route],.start,rfl⟩
  | succ d ih =>
    obtain ⟨u,eu⟩ := parent_exists g s v d e
    obtain ⟨edge,prev⟩ := parent_layer g s u v d e eu
    obtain ⟨vs,ev,p,l⟩ := ih u prev
    exact ⟨vs++[v],by simp [route,eu,ev],p.step edge,by simp [l]⟩

theorem shortestPath_correct (g : Adj n) (s v : Fin n) (d : ℕ)
    (e : distance g s v = some d) :
    ∃ vs, shortestPath g s v = some (s::vs) ∧ Path g s v vs ∧
      vs.length = d ∧ ∀ k < d, ¬Walk g s v k := by
  obtain ⟨vs,ev,p,l⟩ := route_correct g s v d e
  exact ⟨vs,by simp [shortestPath,e,ev],p,l,(distance_sound g s v d e).2⟩

theorem distance_order_independent (g h : Adj n) (s v : Fin n)
    (same : ∀ a b, Edge g a b ↔ Edge h a b) :
    distance g s v = distance h s v := by
  have transfer {a b : Adj n} (e : ∀ x y, Edge a x y → Edge b x y)
      {v : Fin n} {d : ℕ} (p : Walk a s v d) : Walk b s v d := by
    induction p with
    | start => exact .start
    | step p edge ih => exact ih.step (e _ _ edge)
  cases eq : distance g s v with
  | none =>
    apply Eq.symm
    apply (distance_none_iff h s v).mpr
    rintro ⟨k,w⟩
    exact (distance_none_iff g s v).mp eq ⟨k,transfer (fun x y => (same x y).mpr) w⟩
  | some d =>
    have spec := (distance_iff g s v d).mp eq
    exact ((distance_iff h s v d).mpr
      ⟨transfer (fun x y => (same x y).mp) spec.1,
         fun k lt p => spec.2 k lt (transfer (fun x y => (same x y).mpr) p)⟩).symm

/-- A nonempty proper ancestry chain in the BFS tree, oriented down the tree. -/
inductive TreePath (g : Adj n) (s : Fin n) (u : Fin n) : Fin n → ℕ → Prop
  | refl : TreePath g s u u 0
  | step {v w d} : TreePath g s u v d → parent g s w = some v → TreePath g s u w (d+1)

theorem treePath_distance {g : Adj n} {s u v : Fin n} {d k : ℕ}
    (h : TreePath g s u v k) (init : distance g s u = some d) :
    distance g s v = some (d+k) := by
  induction h with
  | refl => exact init
  | step h edge ih =>
    obtain ⟨_,j,hj,out⟩ := parent_correct g s _ _ edge
    rw [ih,Option.some.injEq] at hj
    simpa [← hj] using out

theorem edge_distance_bound (g : Adj n) (s u v : Fin n) (d : ℕ)
    (dist : distance g s u = some d) (edge : Edge g u v) :
    ∃ j ≤ d+1, distance g s v = some j :=
  distance_complete g s v (d+1) ((distance_sound g s u d dist).1.step edge)

/-- Forward edges would have to go down at least two tree edges, which
contradicts the shortest-path inequality. -/
theorem no_forward_edge (g : Adj n) (s u v : Fin n) (d k : ℕ)
    (dist : distance g s u = some d) (ancestry : TreePath g s u v k)
    (long : 2 ≤ k) (edge : Edge g u v) : False := by
  have exact' := treePath_distance ancestry dist
  obtain ⟨j,hj,e⟩ := edge_distance_bound g s u v d dist edge
  rw [exact',Option.some.injEq] at e
  omega

/-- This depth bound applies to all directed edges, hence to cross edges. -/
theorem directed_cross_bound (g : Adj n) (s u v : Fin n) {i j : ℕ}
    (du : distance g s u = some i) (dv : distance g s v = some j)
    (e : Edge g u v) : j ≤ i+1 := by
  obtain ⟨k,hk,h⟩ := edge_distance_bound g s u v i du e
  rw [dv,Option.some.injEq] at h
  omega

theorem directed_back_bound (g : Adj n) (s u v : Fin n) {i j k : ℕ}
    (du : distance g s u = some i) (dv : distance g s v = some j)
    (h : TreePath g s v u k) : j ≤ i := by
  have e := treePath_distance h dv
  rw [du,Option.some.injEq] at e
  omega

theorem undirected_level_bound (g : Adj n) (s u v : Fin n) {i j : ℕ}
    (du : distance g s u = some i) (dv : distance g s v = some j)
    (sym : ∀ a b, Edge g a b → Edge g b a) (edge : Edge g u v) :
    i ≤ j+1 ∧ j ≤ i+1 :=
  ⟨directed_cross_bound g s v u dv du (sym _ _ edge),directed_cross_bound g s u v du dv edge⟩

theorem undirected_no_back_edge (g : Adj n) (s u v : Fin n) (d k : ℕ)
    (dv : distance g s v = some d) (ancestry : TreePath g s v u k) (long : 2 ≤ k)
    (sym : ∀ a b, Edge g a b → Edge g b a) (edge : Edge g u v) : False :=
  no_forward_edge g s v u d k dv ancestry long (sym _ _ edge)

theorem undirected_cross_ordered (g : Adj n) (s u v : Fin n) {i j : ℕ}
    (du : distance g s u = some i) (dv : distance g s v = some j)
    (forward : i ≤ j) (edge : Edge g u v) : j = i ∨ j = i+1 := by
  have h := directed_cross_bound g s u v du dv edge
  omega

end CLRS.GraphAlgorithms.BFS
