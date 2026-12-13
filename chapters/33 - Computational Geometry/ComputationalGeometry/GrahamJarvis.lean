import ComputationalGeometry.GrahamTurns
import Mathlib.Data.List.Perm.Subperm

namespace CLRS.ComputationalGeometry.Jarvis

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Graham

def better (a b c : Point K) : Point K :=
  if orient a b c < 0 ∨ (orient a b c = 0 ∧ distanceSq a b < distanceSq a c) then c else b

def next (points : List (Point K)) (a : Point K) : Point K :=
  points.foldl (better a) a

/-- At each step, the edge has the whole input on its left and takes the
farthest endpoint among collinear choices. -/
def Edge (points : List (Point K)) (a b : Point K) : Prop :=
  a ∈ points ∧ b ∈ points ∧ a ≠ b ∧
  ∀ c ∈ points, 0 ≤ orient a b c ∧
    (orient a b c = 0 → c ≠ b → distanceSq a c < distanceSq a b)

theorem better_right (a b c : Point K) : better a b c = b ∨ better a b c = c := by
  unfold better
  split <;> simp

theorem better_keeps {points : List (Point K)} {a b c : Point K} (edge : Edge points a b)
    (hc : c ∈ points) : better a b c = b := by
  have side := edge.2.2.2 c hc
  by_cases e : c=b
  · subst c
    exact (better_right a b b).elim id id
  · apply if_neg
    rintro (turn | ⟨col,far⟩)
    · exact (not_lt_of_ge side.1) turn
    · exact (not_lt_of_ge (side.2 col e).le) far

theorem better_selects {points : List (Point K)} {a b c : Point K} (edge : Edge points a b)
    (hc : c ∈ points) : better a c b = b := by
  by_cases same : c=b
  · subst c
    exact (better_right a b b).elim id id
  · have side := edge.2.2.2 c hc
    apply if_pos
    rw [orient_swap]
    rcases eq_or_lt_of_le side.1 with zero | pos
    · rw [← zero,neg_zero]
      exact Or.inr ⟨rfl,side.2 zero.symm same⟩
    · exact Or.inl (neg_neg_of_pos pos)

theorem next_correct {points : List (Point K)} {a b : Point K} (h : Edge points a b) :
    next points a = b := by
  have keep (l : List (Point K)) (sub : ∀ c ∈ l, c ∈ points) :
      l.foldl (better a) b = b := by
    induction l with
    | nil => rfl
    | cons c t ih =>
      rw [List.foldl_cons,better_keeps h (sub c (by simp))]
      exact ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
  have hit (l : List (Point K)) (start : Point K) (hm : start ∈ points)
      (inl : b ∈ l) (sub : ∀ c ∈ l, c ∈ points) :
      l.foldl (better a) start = b := by
    induction l generalizing start with
    | nil => simp at inl
    | cons c t ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp inl with e | rest
      · subst c
        rw [better_selects h hm]
        exact keep t (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      · apply ih _ _ rest (fun x hx => sub x (List.mem_cons_of_mem _ hx))
        rcases better_right a start c with e | e
        · exact e.symm ▸ hm
        · exact e.symm ▸ sub c (by simp)
  exact hit points a h.1 h.2.1 (fun _ hx => hx)

private theorem boundary_convex (a b : Point K) :
    Convex K {z | 0 ≤ orient a b z ∧ (orient a b z = 0 → z ∈ segment K a b)} := by
  intro u hu v hv s t hs ht sum
  change (0 ≤ orient a b u ∧ _) at hu
  change (0 ≤ orient a b v ∧ _) at hv
  change 0 ≤ orient a b (s • u+t • v) ∧ _
  rw [orient_mix _ _ _ _ _ _ sum]
  refine ⟨add_nonneg (mul_nonneg hs hu.1) (mul_nonneg ht hv.1),fun zero => ?_⟩
  by_cases zs : s=0
  · have et : t=1 := by linarith
    have zv : orient a b v = 0 := by simpa [zs,et] using zero
    simpa [zs,et] using hv.2 zv
  by_cases zt : t=0
  · have es : s=1 := by linarith
    have zu : orient a b u = 0 := by simpa [zt,es] using zero
    simpa [zt,es] using hu.2 zu
  have prod := add_eq_zero_iff_of_nonneg (mul_nonneg hs hu.1) (mul_nonneg ht hv.1)
  have both := prod.mp zero
  have zu := (mul_eq_zero.mp both.1).resolve_left zs
  have zv := (mul_eq_zero.mp both.2).resolve_left zt
  exact (convex_segment (𝕜 := K) a b) (hu.2 zu) (hv.2 zv) hs ht sum

private theorem segment_dist {a b z : Point K} (ne : a ≠ b)
    (segmentz : z ∈ segment K a b) (notEnd : z ≠ b) : distanceSq a z < distanceSq a b := by
  obtain ⟨s,t,hs,ht,sum,eq⟩ := segmentz
  have lt : t<1 := by
    by_contra! h
    have e : t=1 := by linarith
    have e' : s=0 := by linarith
    exact notEnd (by simpa [e,e'] using eq.symm)
  have factor : t^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr lt) (by linarith : 0 < 1+t)]
  have ds := mul_lt_mul_of_pos_right factor (distance_positive ne)
  have e : distanceSq a z = t^2 * distanceSq a b := by
    rw [← eq]
    obtain rfl : s=1-t := by linarith
    change (a.1-((1-t)*a.1+t*b.1))^2 + (a.2-((1-t)*a.2+t*b.2))^2 = _
    unfold distanceSq
    ring
  rw [e]
  simpa using ds

theorem edge_of_turns {points : List (Point K)} {a b : Point K} {rest : List (Point K)}
    (cover : hull points = hull (b::a::rest)) (ha : a ∈ points) (hb : b ∈ points)
    (ne : a ≠ b) (turns : AllTurns (b::a::rest)) :
    Edge points a b := by
  have contain : hull points ⊆ {z | 0 ≤ orient a b z ∧ (orient a b z = 0 → z ∈ segment K a b)} := by
    rw [cover]
    apply hull_min (boundary_convex a b)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp,fun _ => right_mem_segment K a x⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by simp,fun _ => left_mem_segment K x b⟩
      · have turn := (List.pairwise_cons.mp turns.1).1 x hx
        have positive : 0 < orient a b x := by rw [← orient_cyclic]; exact turn
        exact ⟨positive.le,fun h => False.elim (positive.ne' h)⟩
  refine ⟨ha,hb,ne,fun c hc => ?_⟩
  obtain ⟨left,line⟩ := contain (hull_mem_of_mem hc)
  exact ⟨left,fun flat neq => segment_dist ne (line flat) neq⟩

/-- Output-sensitive gift wrapping. Stop when the start is reached.
Fuel allows total execution for every input and arbitrary caller-supplied starts. -/
def walk (points : List (Point K)) (start : Point K) : ℕ → Point K → List (Point K)
  | 0,_ => []
  | fuel+1,a =>
    let b := next points a
    if b=start then [a] else a::walk points start fuel b

private theorem linear_edge (points pre suf : List (Point K)) (a b : Point K)
    (cover : hull points = hull (pre++a::b::suf))
    (sub : ∀ x ∈ pre++a::b::suf, x ∈ points)
    (nd : (pre++a::b::suf).Nodup)
    (order : AllTurns (pre++a::b::suf).reverse) : next points a = b := by
  have shape : (pre++a::b::suf).reverse = suf.reverse++(b::a::pre.reverse) := by
    simp [List.reverse_append,List.append_assoc]
  rw [shape] at order
  have final := allTurns_rotate _ _ order
  have norm : (b::a::pre.reverse)++suf.reverse = b::a::(pre.reverse++suf.reverse) := rfl
  rw [norm] at final
  apply next_correct
  apply edge_of_turns (rest:=pre.reverse++suf.reverse) _ (sub a (by simp)) (sub b (by simp)) _ final
  · rw [cover]
    exact hull_congr (by intro x; simp [or_assoc,or_left_comm,or_comm])
  · exact fun eq => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [eq])

private theorem wrap_edge (points mid : List (Point K)) (start a : Point K)
    (cover : hull points = hull ((start::mid)++[a]))
    (sub : ∀ x ∈ (start::mid)++[a], x ∈ points)
    (nd : ((start::mid)++[a]).Nodup)
    (order : AllTurns ((start::mid)++[a]).reverse) : next points a = start := by
  have shape : ((start::mid)++[a]).reverse = (a::mid.reverse)++[start] := by
    simp [List.reverse_append,List.append_assoc]
  rw [shape] at order
  have final := (allTurns_move_head start (a::mid.reverse)).mpr order
  apply next_correct
  apply edge_of_turns (rest:=mid.reverse) _ (sub a (by simp)) (sub start (by simp)) _ final
  · rw [cover]
    exact hull_congr (by intro x; simp [or_assoc,or_left_comm,or_comm])
  · exact fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])

private theorem singleton_next (points : List (Point K)) (a : Point K)
    (cover : hull points = hull [a]) : next points a = a := by
  have same (x : Point K) (h : x ∈ points) : x=a := by
    have e := hull_mem_of_mem h
    rw [cover] at e
    have k : pointSet [a] = {a} := by ext y; simp [pointSet]
    rwa [hull,k,convexHull_singleton,Set.mem_singleton_iff] at e
  have loop (l : List (Point K)) (h : ∀ x ∈ l, x=a) : l.foldl (better a) a = a := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,h x (by simp),(better_right a a a).elim id id]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact loop points same

/-- The scan-based successor oracle traverses all vertices in the verified
counterclockwise hull order. The proof does not run Graham inside the oracle. -/
theorem walk_eq (points : List (Point K)) (start : Point K) (pre : List (Point K))
    (a : Point K) (rest : List (Point K)) (fuel : ℕ)
    (enough : rest.length+1 ≤ fuel)
    (head : (pre++a::rest).head? = some start)
    (cover : hull points = hull (pre++a::rest))
    (sub : ∀ x ∈ pre++a::rest, x ∈ points)
    (nd : (pre++a::rest).Nodup)
    (order : AllTurns (pre++a::rest).reverse) :
    walk points start fuel a = a::rest := by
  induction rest generalizing pre a fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k =>
      have nextEq : next points a = start := by
        cases pre with
        | nil =>
          have e : a=start := by simpa using head
          rw [singleton_next points a cover,e]
        | cons p tail =>
          have e : p=start := by simpa using head
          subst p
          exact wrap_edge points tail start a cover sub nd order
      simp [walk,nextEq]
  | cons b rest ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have nextEq := linear_edge points pre rest a b cover sub nd order
      have startBefore : start ∈ pre++[a] := by
        cases pre with
        | nil =>
          have e : a=start := by simpa using head
          simp [e]
        | cons p tail =>
          have e : p=start := by simpa using head
          simp [e]
      have shape : (pre++[a])++b::rest = pre++a::b::rest := by simp
      have splitN := List.nodup_append.mp (show ((pre++[a])++b::rest).Nodup from shape ▸ nd)
      have ne : b ≠ start := by
        intro e
        have nb := e.symm ▸ startBefore
        exact splitN.2.2 nb (by simp)
      rw [walk,nextEq,if_neg ne]
      congr 1
      apply ih (pre++[a]) b k (by simp at enough; omega)
      · simpa only [shape] using head
      · simpa only [shape] using cover
      · simpa only [shape] using sub
      · simpa only [shape] using nd
      · simpa only [shape] using order

private def preferLower (a b : Point K) : Point K :=
  if bottomKey a ≤ bottomKey b then a else b

private theorem preferLower_lower (a b : Point K) :
    bottomKey (preferLower a b) ≤ bottomKey a ∧ bottomKey (preferLower a b) ≤ bottomKey b ∧
      (preferLower a b = a ∨ preferLower a b = b) := by
  unfold preferLower
  split
  · exact ⟨le_rfl,by assumption,Or.inl rfl⟩
  · exact ⟨le_of_not_ge (by assumption),le_rfl,Or.inr rfl⟩

private theorem foldLower (a : Point K) (l : List (Point K)) :
    let low := l.foldl preferLower a
    low ∈ a::l ∧ ∀ x ∈ a::l, bottomKey low ≤ bottomKey x := by
  induction l generalizing a with
  | nil => simp
  | cons b rest ih =>
    let c := preferLower a b
    have e := preferLower_lower a b
    obtain ⟨mem,low⟩ := ih c
    change rest.foldl preferLower c ∈ a::b::rest ∧
      ∀ x ∈ a::b::rest, bottomKey (rest.foldl preferLower c) ≤ bottomKey x
    constructor
    · rcases List.mem_cons.mp mem with eq | hr
      · rcases e.2.2 with ea | eb
        · exact List.mem_cons.mpr (Or.inl (eq.trans ea))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (eq.trans eb))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (low c (by simp)).trans e.1
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact (low c (by simp)).trans e.2.1
        · exact low x (List.mem_cons_of_mem _ hx)

/-- Linear starting-point selection by the bottom-left lexicographic key. -/
def startPoint : List (Point K) → Option (Point K)
  | [] => none
  | a::l => some (l.foldl preferLower a)

theorem startPoint_eq_head (points : List (Point K)) :
    startPoint points = (sortBy bottomKey points).head? := by
  have p := sortBy_perm bottomKey points
  have ordered := sortBy_sorted bottomKey points
  cases points with
  | nil => simp [startPoint,sortBy]
  | cons a t =>
    cases eq : sortBy bottomKey (a::t) with
    | nil =>
      rw [eq] at p
      have impossible := p.length_eq
      simp at impossible
    | cons b rest =>
      rw [eq] at p ordered
      obtain ⟨mem,bnd⟩ := foldLower a t
      have bmem := p.mem_iff.mp (List.mem_cons_self (a := b))
      have lowmem := p.mem_iff.mpr mem
      have bm := (List.mem_cons.mp lowmem).elim
        (fun e => e.symm ▸ (le_rfl : bottomKey b ≤ bottomKey b))
        (fun h => (List.pairwise_cons.mp ordered).1 _ h)
      have key := le_antisymm (bnd b bmem) bm
      have point : t.foldl preferLower a = b := by
        have pair := congrArg (fun z : K ×ₗ K => ofLex z) key
        exact Prod.ext (congrArg Prod.snd pair) (congrArg Prod.fst pair)
      simp [startPoint,point]

def run (points : List (Point K)) : List (Point K) :=
  match startPoint points with
  | none => []
  | some first => walk points first points.length first

theorem run_eq_graham (points : List (Point K)) : run points = Graham.run points := by
  have cover := (run_hull points).symm
  have nd := (run_shape points).1
  have sub := run_subset points
  have order := run_ccw points
  have size := (nd.subperm sub).length_le
  unfold run
  rw [startPoint_eq_head]
  cases eq : sortBy bottomKey points with
  | nil => simp [Graham.run,eq]
  | cons p rest =>
    simp only [Graham.run,eq,List.head?_cons] at cover nd sub order size ⊢
    let course := (scanFrom [] (prepare p rest)).reverse
    change walk points p points.length p = p::course
    change hull points = hull (p::course) at cover
    change (p::course).Nodup at nd
    change (∀ x ∈ p::course, x ∈ points) at sub
    change AllTurns ((p::course).reverse) at order
    change course.length+1 ≤ points.length at size
    exact walk_eq points p [] p course points.length size rfl cover sub nd order

theorem run_vertices (points : List (Point K)) (x : Point K) :
    x ∈ run points ↔ x ∈ (hull points).extremePoints K := by
  rw [run_eq_graham]
  exact Graham.run_vertices points x

def rounds (points : List (Point K)) (start : Point K) : ℕ → Point K → ℕ
  | 0,_ => 0
  | fuel+1,a =>
    let b := next points a
    if b=start then 1 else rounds points start fuel b+1

theorem rounds_eq (points : List (Point K)) (start : Point K) (fuel : ℕ) (a : Point K) :
    rounds points start fuel a = (walk points start fuel a).length := by
  induction fuel generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [rounds,walk]
    split
    · simp
    · simp [ih]

/-- At most n initial key comparisons, followed by one n-point scan per vertex. -/
def operationLedger (points : List (Point K)) : ℕ × ℕ :=
  match startPoint points with
  | none => (0,0)
  | some start => (points.length-1, points.length*rounds points start points.length start)

theorem operationLedger_eq (points : List (Point K)) :
    operationLedger points = (points.length-1, points.length*(run points).length) := by
  unfold operationLedger run
  cases h : startPoint points with
  | none =>
    cases points with
    | nil => rfl
    | cons a l => simp [startPoint] at h
  | some p =>
    change (points.length-1,points.length * rounds points p points.length p) = (points.length-1,points.length * (walk points p points.length p).length)
    rw [rounds_eq]

end CLRS.ComputationalGeometry.Jarvis
