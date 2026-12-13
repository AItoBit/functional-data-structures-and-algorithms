import SpanningTrees.AlternativeConnectivity
import SpanningTrees.Exchange

namespace CLRS.SpanningTrees

variable {E V C : Type*} [DecidableEq E]

/-- A quotient walk lifts through the precontracted connected components
and then takes the original edges designated by the quotient graph. -/
theorem lift_contract {ends : E → V × V} {T A : Finset E} (rep : V → C)
    (fibers : ∀ x y, rep x = rep y → Reach ends T x y)
    {x y : V}
    (h : Reach (fun e => (rep (ends e).1,rep (ends e).2)) A (rep x) (rep y)) :
    Reach ends (T ∪ A) x y := by
  obtain ⟨vs,h⟩ := h
  have lift (u v : C) (xs : List C)
      (path : Walk (fun e => (rep (ends e).1,rep (ends e).2)) A u xs v) :
      ∀ p q, rep p = u → rep q = v → Reach ends (T ∪ A) p q := by
    induction path with
    | nil u =>
      intro p q hp hq
      exact (fibers p q (hp.trans hq.symm)).mono Finset.subset_union_left
    | @cons e u v xs z m j trail ih =>
      intro p q hp hq
      have toEdge (a b : V) (je : Joins ends e a b)
          (ha : rep a = u) (hb : rep b = v) :
          Reach ends (T ∪ A) p q :=
        (((fibers p a (hp.trans ha.symm)).mono Finset.subset_union_left).trans
          (Reach.edge (Finset.mem_union.mpr (.inr m)) je)).trans (ih b q hb hq)
      rcases j with j|j
      · exact toEdge _ _ (.inl rfl) (congrArg Prod.fst j) (congrArg Prod.snd j)
      · exact toEdge _ _ (.inr rfl) (congrArg Prod.snd j) (congrArg Prod.fst j)
  exact lift _ _ _ h x y rfl rfl

theorem project_contract {ends : E → V × V} {T A : Finset E} (rep : V → C)
    (constant : ∀ e ∈ T, rep (ends e).1 = rep (ends e).2)
    {x y : V} (h : Reach ends (T ∪ A) x y) :
    Reach (fun e => (rep (ends e).1,rep (ends e).2)) A (rep x) (rep y) := by
  obtain ⟨xs,h⟩ := h
  induction h with
  | nil => exact Reach.refl _ _ _
  | @cons e u v xs z m j trail ih =>
    rcases Finset.mem_union.mp m with mt | ma
    · have eq := constant e mt
      rcases j with j|j
      · rw [j] at eq
        rwa [eq]
      · rw [j] at eq
        rwa [← eq]
    · have step : Reach (fun e => (rep (ends e).1, rep (ends e).2)) A (rep u) (rep v) := by
        apply Reach.edge ma
        rcases j with j|j
        · exact .inl (by simp [j])
        · exact .inr (by simp [j])
      exact step.trans ih

theorem connected_contract_iff {ends : E → V × V} {T A : Finset E} (rep : V → C)
    (onto : Function.Surjective rep)
    (fibers : ∀ x y, rep x = rep y → Reach ends T x y)
    (constant : ∀ e ∈ T, rep (ends e).1 = rep (ends e).2) :
    Connected ends (T ∪ A) ↔ Connected (fun e => (rep (ends e).1,rep (ends e).2)) A := by
  constructor
  · intro h p q
    obtain ⟨x,rfl⟩ := onto p
    obtain ⟨y,rfl⟩ := onto q
    exact project_contract rep constant (h x y)
  · intro h p q
    exact lift_contract rep fibers (h _ _)

namespace Problems

structure ContractedEdge where
  src : ℕ
  dst : ℕ
  orig : Edge
  deriving DecidableEq, BEq, Repr

def ContractedEdge.weight (e : ContractedEdge) := e.orig.weight

def initialEdges (es : List Edge) : List ContractedEdge :=
  es.map fun e => ⟨e.src,e.dst,e⟩

def cheapestAt (u : ℕ) (es : List ContractedEdge) : Option ContractedEdge :=
  es.foldl (fun picked e =>
    if (e.src == u || e.dst == u) && e.src != e.dst then
      match picked with
      | none => some e
      | some a => some (if e.weight < a.weight then e else a)
    else picked) none

def selectEdges (n : ℕ) (es : List ContractedEdge) : List ContractedEdge :=
  ((List.range n).foldl (fun (taken,marked) u =>
    if marked.contains u then (taken,marked)
    else
      match cheapestAt u es with
      | none => (taken,marked)
      | some e => (e :: taken,e.src :: e.dst :: marked)) ([],[])).1

def addMinimum (es : List ContractedEdge) (e : ContractedEdge) : List ContractedEdge :=
  match es with
  | [] => [e]
  | f :: fs =>
    if e.src == f.src && e.dst == f.dst then
      (if e.weight < f.weight then e else f) :: fs
    else f :: addMinimum fs e

/-- Renaming drops self loops and keeps just the lightest edge for each
remaining unordered pair, preserving the original edge identifier. -/
def reducePhase (n : ℕ) (es : List ContractedEdge) :
    ℕ × List ContractedEdge × List Edge :=
  let chosen := selectEdges n es
  let reps := components n (chosen.map fun e => ⟨e.src,e.dst,e.weight⟩)
  let ids := reps.toList.eraseDups
  let reduced := es.foldl (fun acc e =>
    let u := ids.idxOf (label reps e.src)
    let v := ids.idxOf (label reps e.dst)
    if u = v then acc else addMinimum acc ⟨min u v,max u v,e.orig⟩) []
  (ids.length,reduced,chosen.map ContractedEdge.orig)

theorem half_of_component_sizes (sizes : List ℕ)
    (h : ∀ k ∈ sizes, 2 ≤ k) : 2*sizes.length ≤ sizes.sum := by
  induction sizes with
  | nil => decide
  | cons k ks ih =>
    have step : 2 ≤ k := h k (by simp)
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.sum_cons]
    omega

/-- Cost accounting for k contraction phases under a linear-per-edge
phase model with nonincreasing edge counts. -/
theorem phase_work (m : ℕ) (edges : List ℕ) (h : ∀ k ∈ edges, k ≤ m) :
    edges.sum ≤ edges.length*m := by
  induction edges with
  | nil => simp
  | cons k ks ih =>
    have step := h k (by simp)
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

end Problems
end CLRS.SpanningTrees
