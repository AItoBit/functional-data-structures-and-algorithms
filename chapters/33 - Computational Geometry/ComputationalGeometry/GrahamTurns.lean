import ComputationalGeometry.GrahamExtreme

namespace CLRS.ComputationalGeometry.Graham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem turn_four {p a b c d : Point K}
    (hbc : 0 < orient p b c) (hab : 0 < orient p a b)
    (hbd : 0 < orient p b d) (hac : 0 < orient p a c)
    (hcd : 0 < orient p c d) (first : 0 < orient a b c) (second : 0 < orient b c d) :
    0 < orient a b d ∧ 0 < orient a c d := by
  have one : orient a b d * orient p b c =
      orient a b c * orient p b d + orient b c d * orient p a b := by unfold orient; ring
  have two : orient a c d * orient p b c =
      orient a b c * orient p c d + orient b c d * orient p a c := by unfold orient; ring
  constructor
  · have e := add_pos (mul_pos first hbd) (mul_pos second hab)
    rw [← one] at e
    exact pos_of_mul_pos_left e hbc.le
  · have e := add_pos (mul_pos first hcd) (mul_pos second hac)
    rw [← two] at e
    exact pos_of_mul_pos_left e hbc.le

/-- All triples in a reverse stack turn left, including nonadjacent triples. -/
def AllTurns : List (Point K) → Prop
  | b::t => t.Pairwise (fun a z => 0 < orient z a b) ∧ AllTurns t
  | [] => True

private theorem turn_extend (p c b a : Point K) (rest : List (Point K))
    (chain : RayStack p (c::b::a::rest)) (old : AllTurns (b::a::rest))
    (localTurn : 0 < orient a b c) : AllTurns (c::b::a::rest) := by
  have cb := (List.pairwise_cons.mp chain).1
  have cr := (List.pairwise_cons.mp chain).2
  have bb := (List.pairwise_cons.mp cr).1
  have br := (List.pairwise_cons.mp cr).2
  have aa := (List.pairwise_cons.mp br).1
  have corners (x : Point K) (hx : x ∈ a::rest) : 0 < orient x b c := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact localTurn
    · have h := (List.pairwise_cons.mp old.1).1 x hx
      exact (turn_four (bb a (by simp)) (aa x hx) (cb a (by simp))
        (bb x (by simp [hx])) (cb b (by simp)) h localTurn).2
  refine ⟨List.pairwise_cons.mpr ⟨corners,?_⟩,old⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have mi : (a::rest)[i] ∈ a::rest := List.getElem_mem hi
  have mj : (a::rest)[j] ∈ a::rest := List.getElem_mem hj
  have oldTurn := (List.pairwise_iff_getElem.mp old.1) i j hi hj lt
  have ray := (List.pairwise_iff_getElem.mp br) i j hi hj lt
  exact (turn_four (bb (a::rest)[i] mi) ray (cb (a::rest)[i] (by simp [mi]))
    (bb (a::rest)[j] mj) (cb b (by simp)) oldTurn (corners _ mi)).1

theorem allTurns_of_leftTurns (p : Point K) (stack : List (Point K))
    (order : RayStack p stack) (turns : LeftTurns stack) : AllTurns stack := by
  induction stack with
  | nil => trivial
  | cons c tail ih =>
    cases tail with
    | nil => simp [AllTurns]
    | cons b tail =>
      cases tail with
      | nil => simp [AllTurns]
      | cons a rest =>
        have old := ih (List.pairwise_cons.mp order).2 turns.2
        exact turn_extend p c b a rest order old turns.1

theorem sorted_stack_turns (p : Point K) (rays : List (Point K))
    (h : rays.Pairwise (fun a b => 0 < orient p a b)) : AllTurns (scanFrom [] rays) :=
  allTurns_of_leftTurns p _ (scanFrom_rayStack p [] rays (by simp [RayStack]) h (by simp [After]))
    (scan_turns [] rays trivial)

theorem allTurns_append_last (l : List (Point K)) (p : Point K) :
    AllTurns (l++[p]) ↔ RayStack p l ∧ AllTurns l := by
  induction l with
  | nil => simp [AllTurns,RayStack]
  | cons a t ih =>
    simp only [List.cons_append,AllTurns,ih,RayStack,List.pairwise_append,List.pairwise_singleton,
      List.mem_singleton,forall_eq,List.pairwise_cons,true_and,and_true]
    tauto

theorem allTurns_move_head (a : Point K) (l : List (Point K)) :
    AllTurns (a::l) ↔ AllTurns (l++[a]) := by
  rw [allTurns_append_last,AllTurns]
  constructor <;> rintro ⟨h,tail⟩ <;> refine ⟨h.imp ?_,tail⟩
  · intro x y turn
    rw [orient_cyclic a y x]
    exact turn
  · intro x y turn
    rw [← orient_cyclic a y x]
    exact turn

theorem allTurns_rotate (l r : List (Point K)) (h : AllTurns (l++r)) :
    AllTurns (r++l) := by
  induction l generalizing r with
  | nil => simpa using h
  | cons a t ih =>
    have moved := (allTurns_move_head a (t++r)).mp h
    have result := ih (r++[a]) (by simpa only [List.append_assoc] using moved)
    simpa only [List.append_assoc,List.singleton_append] using result

theorem orient_mix (a b u v : Point K) (s t : K) (sum : s+t=1) :
    orient a b (s • u+t • v) = s*orient a b u + t*orient a b v := by
  obtain rfl : t=1-s := by linarith
  unfold orient
  change (b.1-a.1)*((s*u.2+(1-s)*v.2)-a.2) -
    (b.2-a.2)*((s*u.1+(1-s)*v.1)-a.1) = _
  ring

theorem convex_left_halfplane (a b : Point K) : Convex K {x | 0 ≤ orient a b x} := by
  intro u hu v hv s t hs ht sum
  change 0 ≤ orient a b u at hu
  change 0 ≤ orient a b v at hv
  change 0 ≤ orient a b (s • u+t • v)
  rw [orient_mix _ _ _ _ _ _ sum]
  exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)

theorem extreme_two_edges {l : List (Point K)} {a x b : Point K} (hx : x ∈ l)
    (turn : 0 < orient a x b)
    (one : ∀ z ∈ l, 0 ≤ orient a x z)
    (two : ∀ z ∈ l, 0 ≤ orient x b z) : x ∈ (hull l).extremePoints K := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hull_mem_of_mem hx,fun u hu v hv inter => ?_⟩
  have one' : hull l ⊆ {z | 0 ≤ orient a x z} := hull_min (convex_left_halfplane _ _) one
  have two' : hull l ⊆ {z | 0 ≤ orient x b z} := hull_min (convex_left_halfplane _ _) two
  obtain ⟨s,t,hs,ht,sum,eq⟩ := inter
  have zero {m n : Point K} (left : 0 ≤ orient m n u) (right : 0 ≤ orient m n v)
      (atX : orient m n x = 0) : orient m n u = 0 := by
    have id := orient_mix m n u v s t sum
    rw [eq,atX] at id
    have r := mul_nonneg ht.le right
    by_contra! e
    have pos := mul_pos hs (lt_of_le_of_ne left (Ne.symm e))
    linarith
  have az := zero (one' hu) (one' hv) (orient_self_end a x)
  have bz := zero (two' hu) (two' hv) (orient_self_right x b)
  have xEq : orient a x b * (u.1-x.1) =
      (b.1-x.1)*orient a x u - (x.1-a.1)*orient x b u := by unfold orient; ring
  have yEq : orient a x b * (u.2-x.2) =
      (b.2-x.2)*orient a x u - (x.2-a.2)*orient x b u := by unfold orient; ring
  rw [az,bz] at xEq yEq
  simp only [mul_zero,sub_zero] at xEq yEq
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp xEq).resolve_left turn.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp yEq).resolve_left turn.ne'))

/-- Strict turns imply that the first entry is extreme whenever there are at
least three entries. Rotate the list to apply it to any other entry. -/
theorem allTurns_head_extreme (x y z : Point K) (middle : List (Point K))
    (h : AllTurns ((x::y::middle)++[z])) :
    x ∈ (hull ((x::y::middle)++[z])).extremePoints K := by
  have angle := (allTurns_append_last (x::y::middle) z).mp h
  have turn := (List.pairwise_cons.mp angle.1).1 y (by simp)
  have cyclic : 0 < orient y x z := by rw [← orient_cyclic]; exact turn
  apply extreme_two_edges (a:=y) (b:=z) (by simp) cyclic
  · intro q hq
    have first := h.1
    have cases : q=x ∨ q=y ∨ q∈middle++[z] := by
      simpa only [List.cons_append,List.mem_cons] using hq
    rcases cases with rfl | rfl | rest
    · simp
    · simp
    · have hq := (List.pairwise_cons.mp first).1 q rest
      rw [← orient_cyclic]
      exact hq.le
  · intro q hq
    rcases List.mem_append.mp hq with mem | last
    · rcases List.mem_cons.mp mem with rfl | rest
      · simp
      · have turn := (List.pairwise_cons.mp angle.1).1 q rest
        rw [orient_cyclic x z q]
        exact turn.le
    · have : q=z := List.mem_singleton.mp last
      subst q
      simp

theorem allTurns_mem_extreme {l : List (Point K)} (h : AllTurns l) (large : 3 ≤ l.length)
    {x : Point K} (hx : x ∈ l) : x ∈ (hull l).extremePoints K := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem hx
  have ht := allTurns_rotate left (x::right) h
  have len : 3 ≤ (x::(right++left)).length := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using large
  let rest := right++left
  cases e : rest with
  | nil =>
    change 3 ≤ (x::rest).length at len
    simp [e] at len
  | cons y ys =>
    have nonempty : ys ≠ [] := by
      intro ez
      change 3 ≤ (x::rest).length at len
      simp [e,ez] at len
    let mid := ys.dropLast
    let z := ys.getLast nonempty
    have ez : ys = mid++[z] := (List.dropLast_append_getLast nonempty).symm
    have concrete : (x::right)++left = (x::y::mid)++[z] := by
      simp only [List.cons_append]
      change x::rest = _
      rw [e,ez]
    rw [concrete] at ht
    have ex := allTurns_head_extreme x y z mid ht
    rw [← concrete] at ex
    have eq : hull ((x::right)++left) = hull (left++x::right) := by
      apply hull_congr
      intro q
      simp only [List.mem_append]
      exact or_comm
    rwa [eq] at ex

private theorem pair_extremes (a b : Point K) :
    a ∈ (hull [a,b]).extremePoints K ∧ b ∈ (hull [a,b]).extremePoints K := by
  apply farthest_pair_vertices [a,b] (by simp) (by simp)
  intro x hx y hy
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
  · simpa [distanceSq] using distance_nonneg a b
  · rfl
  · rw [distanceSq_swap]
  · simpa [distanceSq] using distance_nonneg a b

theorem allTurns_extreme {l : List (Point K)} (h : AllTurns l)
    {x : Point K} (hx : x ∈ l) : x ∈ (hull l).extremePoints K := by
  by_cases large : 3 ≤ l.length
  · exact allTurns_mem_extreme h large hx
  · cases l with
    | nil => simp at hx
    | cons a t =>
      cases t with
      | nil =>
        have e : x=a := List.mem_singleton.mp hx
        subst x
        have hullEq : hull [a] = hull [a,a] := hull_congr (fun _ => by simp)
        rw [hullEq]
        exact (pair_extremes a a).1
      | cons b t =>
        cases t with
        | nil =>
          have e : x=a ∨ x=b := by simpa using hx
          rcases e with rfl | rfl
          · exact (pair_extremes x b).1
          · exact (pair_extremes a x).2
        | cons z zs =>
          exact False.elim (large (by simp))

/-- The scan lists its vertices in counterclockwise order, with strictly
positive turns for every ordered triple (written on the reversed stack). -/
theorem run_ccw (points : List (Point K)) : AllTurns (run points).reverse := by
  have sorted := sortBy_sorted bottomKey points
  unfold run
  split
  · trivial
  · rename_i p rest eq
    rw [eq] at sorted
    let rays := prepare p rest
    have order := (prepare_correct p rest (List.pairwise_cons.mp sorted).1).1
    have rs := scanFrom_rayStack p [] rays (by simp [RayStack]) order (by simp [After])
    simp only [scanSorted,List.reverse_cons,List.reverse_reverse]
    exact (allTurns_append_last _ _).mpr ⟨rs,sorted_stack_turns _ _ order⟩

/-- Full output specification, including empty, duplicate and collinear input. -/
theorem run_vertices (points : List (Point K)) (x : Point K) :
    x ∈ run points ↔ x ∈ (hull points).extremePoints K := by
  constructor
  · intro h
    have ex := allTurns_extreme (run_ccw points) (List.mem_reverse.mpr h)
    have eq : hull (run points).reverse = hull points := by
      rw [← run_hull points]
      exact hull_congr (by intro y; simp)
    rwa [eq] at ex
  · exact run_contains_vertices points

end CLRS.ComputationalGeometry.Graham
