import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Basic

namespace CLRS.GraphAlgorithms.Euler

abbrev Edge := ℕ × ℕ

inductive Walk : ℕ → List Edge → ℕ → Prop
  | nil : Walk x [] x
  | cons : Walk y es z → Walk x ((x,y)::es) z

theorem Walk.append {x y z : ℕ} {a b : List Edge}
    (h : Walk x a y) (k : Walk y b z) : Walk x (a++b) z := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem Walk.splice {x y z : ℕ} {a b cycle : List Edge}
    (left : Walk x a y) (right : Walk y b z) (closed : Walk y cycle y) :
    Walk x (a ++ cycle ++ b) z :=
  (left.append closed).append right

def indicator (x v : ℕ) : ℤ := if x = v then 1 else 0

def divergence (v : ℕ) (es : List Edge) : ℤ :=
  (es.map fun (a,b) => indicator a v - indicator b v).sum

theorem walk_divergence {x y : ℕ} {es : List Edge} (h : Walk x es y) (v : ℕ) :
    divergence v es = indicator x v - indicator y v := by
  induction h with
  | nil => simp [divergence]
  | cons h ih =>
    simp only [divergence,List.map_cons,List.sum_cons] at *
    omega

def In (v : ℕ) (es : List Edge) := (es.filter fun e => e.2 == v).length
def Out (v : ℕ) (es : List Edge) := (es.filter fun e => e.1 == v).length

theorem divergence_degrees (v : ℕ) (es : List Edge) :
    divergence v es = (Out v es : ℤ) - (In v es : ℤ) := by
  induction es with
  | nil => simp [divergence,Out,In]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change (indicator a v - indicator b v) + divergence v es = _
    rw [ih]
    by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp [indicator,Out,In,ha,hb,beq_iff_eq] <;> omega

theorem balanced_of_tour (es tour : List Edge) (x : ℕ)
    (trace : Walk x tour x) (exact_edges : tour.Perm es) : ∀ v, In v es = Out v es := by
  intro v
  have e : divergence v tour = divergence v es := (exact_edges.map _).sum_eq
  have z := walk_divergence trace v
  rw [e, divergence_degrees] at z
  omega

/-- Pop a single visited arc, preserving parallel arcs as separate entries. -/
def takeEdge (u : ℕ) : List Edge → Option (ℕ × List Edge)
  | [] => none
  | (x,y) :: es =>
    if x = u then some (y,es) else (takeEdge u es).map fun (v,rest) => (v,(x,y)::rest)

theorem takeEdge_perm {u v : ℕ} {es rest : List Edge} (h : takeEdge u es = some (v,rest)) :
    es.Perm ((u,v)::rest) := by
  induction es generalizing rest with
  | nil => simp [takeEdge] at h
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    by_cases ax : a = u
    · simp [takeEdge,ax] at h
      obtain ⟨rfl,rfl⟩ := h
      subst a
      exact .refl _
    · cases e : takeEdge u es with
      | none => simp [takeEdge,ax,e] at h
      | some o =>
        obtain ⟨t,ts⟩ := o
        simp [takeEdge,ax,e] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ((ih e).cons _).trans (.swap _ _ _)

theorem takeEdge_none {u : ℕ} {es : List Edge} (h : takeEdge u es = none) :
    ∀ v, (u,v) ∉ es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases au : a = u
    · simp [takeEdge,au] at h
    · cases e : takeEdge u es with
      | none => simp [List.mem_cons,au,Ne.symm au,ih e]
      | some o => simp [takeEdge,au,e] at h

/-- Extend a walk as long as its endpoint has an unused outgoing edge. -/
theorem maximal_walk (es : List Edge) (u : ℕ) :
    ∃ endVertex used rest, Walk u used endVertex ∧ es.Perm (used ++ rest) ∧
      ∀ v, (endVertex,v) ∉ rest := by
  cases h : takeEdge u es with
  | none => exact ⟨u,[],es,.nil,.refl _,takeEdge_none h⟩
  | some out =>
    obtain ⟨v,remainder⟩ := out
    have p := takeEdge_perm h
    have len : remainder.length < es.length := by
      have e := p.length_eq
      simp only [List.length_cons] at e
      omega
    obtain ⟨endVertex,used,rest,w,eq,stop⟩ := maximal_walk remainder v
    exact ⟨endVertex,(u,v)::used,rest,.cons w,p.trans (eq.cons _),stop⟩
termination_by es.length
decreasing_by exact len

theorem divergence_append (v : ℕ) (as bs : List Edge) :
    divergence v (as++bs) = divergence v as + divergence v bs := by
  simp [divergence,List.sum_append]

theorem divergence_perm (v : ℕ) {as bs : List Edge} (p : as.Perm bs) :
    divergence v as = divergence v bs := (p.map _).sum_eq

theorem no_out_divergence (v : ℕ) (es : List Edge) (h : ∀ w, (v,w) ∉ es) :
    divergence v es ≤ 0 := by
  have b : Out v es = 0 := by
    unfold Out
    suffices es.filter (fun e => e.1 == v) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro e mem yes
    obtain ⟨x,y⟩ := e
    have eq : x = v := beq_iff_eq.mp yes
    exact h y (eq ▸ mem)
  rw [divergence_degrees,b]
  omega

theorem closed_of_balanced (es : List Edge) (u : ℕ)
    (balanced : ∀ v, divergence v es = 0) :
    ∃ used rest, Walk u used u ∧ es.Perm (used ++ rest) ∧
      (∀ v, divergence v rest = 0) ∧ (∀ v, (u,v) ∉ rest) := by
  obtain ⟨z,used,rest,w,p,stop⟩ := maximal_walk es u
  have eq (v : ℕ) := divergence_perm v p
  have zu : z = u := by
    by_contra ne
    have e := eq z
    rw [balanced,divergence_append,walk_divergence w] at e
    have b := no_out_divergence z rest stop
    simp [indicator,Ne.symm ne] at e
    omega
  subst z
  refine ⟨used,rest,w,p,?_,stop⟩
  intro v
  have e := eq v
  rw [balanced,divergence_append,walk_divergence w,sub_self,zero_add] at e
  exact e.symm

/-- Every vertex named by a traversed arc can be used as a splice point. -/
theorem Walk.split_of_arc {x z : ℕ} {es : List Edge} (w : Walk x es z)
    (a b : ℕ) (mem : (a,b) ∈ es) :
    ∃ pre post, es = pre++post ∧ Walk x pre a ∧ Walk a post z := by
  induction w with
  | nil => simp at mem
  | @cons y es z x w ih =>
    rcases List.mem_cons.mp mem with e | e
    · cases e
      exact ⟨[],_,rfl,.nil,.cons w⟩
    · obtain ⟨pre,post,eq,h₁,h₂⟩ := ih e
      exact ⟨(x,y)::pre,post,by simp [eq],.cons h₁,h₂⟩

theorem Walk.split_tail_of_arc {x z : ℕ} {es : List Edge} (w : Walk x es z)
    (a b : ℕ) (mem : (a,b) ∈ es) :
    ∃ pre post, es = pre++post ∧ Walk x pre b ∧ Walk b post z := by
  induction w with
  | nil => simp at mem
  | @cons y es z x w ih =>
    rcases List.mem_cons.mp mem with e | e
    · cases e
      exact ⟨[_],_,rfl,.cons .nil,w⟩
    · obtain ⟨pre,post,eq,h₁,h₂⟩ := ih e
      exact ⟨(x,y)::pre,post,by simp [eq],.cons h₁,h₂⟩

def Visits (x z : ℕ) (es : List Edge) (v : ℕ) : Prop :=
  ∃ pre post, es = pre++post ∧ Walk x pre v ∧ Walk v post z

theorem entrance {x y z : ℕ} {path used unused : List Edge}
    (walk : Walk y path z) (start : Visits x x used y)
    (cover : ∀ e ∈ path, e ∈ used ++ unused) :
    Visits x x used z ∨ ∃ a b, Visits x x used a ∧ (a,b) ∈ unused := by
  induction walk with
  | nil => exact .inl start
  | @cons b es z a w ih =>
    have here := List.mem_append.mp (cover (a,b) (by simp))
    rcases here with old | new
    · have full : Walk x used x := by
        obtain ⟨before,after,eq,p,q⟩ := start
        rw [eq]
        exact p.append q
      exact ih (Walk.split_tail_of_arc full _ _ old) (fun e h => cover e (by simp [h]))
    · exact .inr ⟨a,b,start,new⟩

/-- The non-isolated part of the graph is reachable from the chosen start.
This is implied by strong connectivity of the chapter's input. -/
def ReachesEdges (es : List Edge) (x : ℕ) : Prop :=
  ∀ a b, (a,b) ∈ es → ∃ p, Walk x p a ∧ ∀ e ∈ p, e ∈ es

theorem finish_by_splicing (es : List Edge) (x : ℕ) (reach : ReachesEdges es x)
    (used unused : List Edge) (tour : Walk x used x) (parts : es.Perm (used ++ unused))
    (bal : ∀ v, divergence v unused = 0) :
    ∃ out, Walk x out x ∧ out.Perm es := by
  cases hu : unused with
  | nil => exact ⟨used,tour, by simpa [hu] using parts.symm⟩
  | cons e tl =>
    obtain ⟨a,b⟩ := e
    have edge : (a,b) ∈ es := parts.mem_iff.mpr (List.mem_append_right _ (by simp [hu]))
    obtain ⟨p,wp,valid⟩ := reach a b edge
    have start : Visits x x used x := ⟨[],used,rfl,.nil,tour⟩
    have link := entrance wp start (fun e h => parts.mem_iff.mp (valid e h))
    have cross : ∃ c d, Visits x x used c ∧ (c,d) ∈ unused := by
      rcases link with atA | has
      · exact ⟨a,b,atA,by simp [hu]⟩
      · exact has
    obtain ⟨c,d,⟨pre,post,eq,hpre,hpost⟩,unusedEdge⟩ := cross
    obtain ⟨cycle,res,wcycle,pieces,balanced,stop⟩ := closed_of_balanced unused c bal
    have hne : cycle ≠ [] := by
      intro empty
      have e := pieces.mem_iff.mp unusedEdge
      exact stop d (by simpa [empty] using e)
    have smaller : res.length < unused.length := by
      have plen := pieces.length_eq
      rw [List.length_append] at plen
      have pos := List.length_pos_iff.mpr hne
      omega
    let bigger := pre ++ cycle ++ post
    have covered : es.Perm (bigger ++ res) := by
      have q := ((List.perm_append_comm (l₁:=post) (l₂:=cycle)).append_left pre).append_right res
      rw [eq] at parts
      exact (parts.trans (pieces.append_left (pre++post))).trans (by
        simpa [bigger,List.append_assoc] using q)
    exact finish_by_splicing es x reach bigger res (hpre.splice hpost wcycle) covered balanced
termination_by unused.length
decreasing_by exact smaller

theorem euler_iff (es : List Edge) (x : ℕ) (reach : ReachesEdges es x) :
    (∃ tour, Walk x tour x ∧ tour.Perm es) ↔ ∀ v, In v es = Out v es := by
  constructor
  · intro ⟨t,w,p⟩
    exact balanced_of_tour es t x w p
  · intro h
    have bal (v : ℕ) : divergence v es = 0 := by rw [divergence_degrees,h,sub_self]
    exact finish_by_splicing es x reach [] es .nil (.refl _) bal

/-- Hierholzer's vertex stack. When there is no outgoing unused edge, pop
the vertex into the output. The list reference searches for the next edge. -/
def walkStack : ℕ → List ℕ → List Edge → List ℕ → List ℕ × List Edge
  | 0, _, unused, tour => (tour,unused)
  | _+1, [], unused, tour => (tour,unused)
  | fuel+1, u::stack, unused, tour =>
    match takeEdge u unused with
    | none => walkStack fuel stack unused (u::tour)
    | some (v,rest) => walkStack fuel (v::u::stack) rest tour

def arcs : List ℕ → List Edge
  | x :: y :: xs => (x,y) :: arcs (y::xs)
  | _ => []

theorem arcs_walk (x : ℕ) (xs : List ℕ) :
    Walk x (arcs (x::xs)) ((x::xs).getLast?.getD x) := by
  induction xs generalizing x with
  | nil => exact .nil
  | cons y ys ih =>
    have e : (x::y::ys).getLast? = (y::ys).getLast? := by simp
    rw [e,arcs]
    have hn : (y::ys).getLast?.isSome = true := by
      cases ys <;> simp
    have eq : ((y::ys).getLast?).getD x = ((y::ys).getLast?).getD y := by
      cases ht : (y::ys).getLast? <;> simp_all
    rw [eq]
    exact .cons (ih y)

def candidateTour (start : ℕ) (es : List Edge) : List ℕ :=
  (walkStack (2*es.length+2) [start] es []).1

/-- This executable certificate checks the endpoint and complete arc
multiset of the candidate. -/
def isTour (start : ℕ) (es : List Edge) (vs : List ℕ) : Bool :=
  (vs.head? == some start) && (vs.getLast? == some start) &&
    decide ((arcs vs).Perm es)

theorem isTour_sound (start : ℕ) (es : List Edge) (vs : List ℕ)
    (h : isTour start es vs = true) :
    Walk start (arcs vs) start ∧ (arcs vs).Perm es := by
  simp only [isTour,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨a,z⟩,p⟩ := h
  cases vs with
  | nil => simp at a
  | cons x xs =>
    simp only [List.head?_cons,Option.some.injEq] at a
    subst x
    exact ⟨by simpa [z] using arcs_walk start xs,p⟩

end CLRS.GraphAlgorithms.Euler
