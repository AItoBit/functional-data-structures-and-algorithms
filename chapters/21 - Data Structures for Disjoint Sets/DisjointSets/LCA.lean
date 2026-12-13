import Mathlib.Data.List.Basic

/-! Tarjan's offline LCA algorithm on a tree with canonical addresses.
A node is identified by its path of child indices from the root. The
first implementation stores components extensionally as member lists.
An active frame's address is its component's ancestor label. -/

namespace CLRS.DisjointSets.LCA
set_option maxHeartbeats 1500000

abbrev Address := List ℕ

inductive Tree where
  | node (children : List Tree)

def lca : Address → Address → Address
  | a::as, b::bs => if a = b then a :: lca as bs else []
  | _, _ => []

@[simp] theorem lca_nil (p : Address) : lca [] p = [] := by cases p <;> rfl
@[simp] theorem lca_nil_right (p : Address) : lca p [] = [] := by cases p <;> rfl

theorem lca_prefix (p a b : Address) :
    lca (p ++ a) (p ++ b) = p ++ lca a b := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [lca, ih]

theorem lca_comm (p q : Address) : lca p q = lca q p := by
  induction p generalizing q with
  | nil => simp
  | cons i p ih =>
    cases q with
    | nil => simp
    | cons j q =>
      by_cases h : i = j
      · subst j
        simp [lca,ih]
      · simp [lca,h,Ne.symm h]

def IsPrefix (p q : Address) : Prop := ∃ rest, q = p ++ rest

theorem lca_longest (p q : Address) :
    IsPrefix (lca p q) p ∧ IsPrefix (lca p q) q ∧
    ∀ a, IsPrefix a p → IsPrefix a q → IsPrefix a (lca p q) := by
  induction p generalizing q with
  | nil =>
    simp only [lca_nil]
    refine ⟨⟨[],rfl⟩,⟨q,rfl⟩,?_⟩
    intro a ha _
    exact ha
  | cons i p ih =>
    cases q with
    | nil =>
      simp only [lca_nil_right]
      exact ⟨⟨_,rfl⟩,⟨[],rfl⟩,fun a _ h => h⟩
    | cons j q =>
      by_cases h : i = j
      · subst j
        obtain ⟨⟨x,hx⟩,⟨y,hy⟩,max⟩ := ih q
        simp only [lca, if_true]
        refine ⟨⟨x,congrArg (i :: ·) hx⟩,⟨y,congrArg (i :: ·) hy⟩,?_⟩
        intro a ha hb
        cases a with
        | nil => exact ⟨_,rfl⟩
        | cons z zs =>
          obtain ⟨r,er⟩ := ha
          obtain ⟨s,es⟩ := hb
          obtain ⟨rfl,rp⟩ := List.cons.inj er
          obtain ⟨_,rq⟩ := List.cons.inj es
          obtain ⟨u,eu⟩ := max zs ⟨r,rp⟩ ⟨s,rq⟩
          exact ⟨u,congrArg (i :: ·) eu⟩
      · simp only [lca,if_neg h]
        refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
        intro a ha hb
        cases a with
        | nil => exact ⟨[],rfl⟩
        | cons z zs =>
          obtain ⟨r,er⟩ := ha
          obtain ⟨s,es⟩ := hb
          exact (h ((List.cons.inj er).1.trans (List.cons.inj es).1.symm)).elim

theorem prefix_depth {a b : Address} (h : IsPrefix a b) : a.length ≤ b.length := by
  obtain ⟨tail,rfl⟩ := h
  simp

/-- Longest common prefix is a common ancestor of greatest depth. -/
theorem least_common_ancestor {p q : Address} :
    IsPrefix (lca p q) p ∧ IsPrefix (lca p q) q ∧
    ∀ r, IsPrefix r p → IsPrefix r q → r.length ≤ (lca p q).length := by
  obtain ⟨hp,hq,max⟩ := lca_longest p q
  exact ⟨hp,hq,fun r h₁ h₂ => prefix_depth (max r h₁ h₂)⟩

abbrev Query := Address × Address
structure Answer where
  query : Query
  ancestor : Address
  deriving DecidableEq, Repr

structure Component where
  ancestor : Address
  members : List Address

/-- Each component contains exactly the black descendants already attached
to one active DFS ancestor. The currently finishing node is black too. -/
def label (q : Address) : List Component → Option Address
  | [] => none
  | c::cs => if q ∈ c.members then some c.ancestor else label q cs

def answerAt (u : Address) (black : List Component) (p : Query) : Option Answer :=
  if u = p.1 then (label p.2 black).map fun a => ⟨p,a⟩
  else if u = p.2 then (label p.1 black).map fun a => ⟨p,a⟩
  else none

def invariant (atNode : Address) (cs : List Component) : Prop :=
  ∀ c ∈ cs, ∀ q ∈ c.members, lca atNode q = c.ancestor

theorem label_correct (atNode q : Address) (cs : List Component)
    (h : invariant atNode cs) (a : Address) (res : label q cs = some a) :
    lca atNode q = a := by
  induction cs with
  | nil => simp [label] at res
  | cons c cs ih =>
    by_cases qmem : q ∈ c.members
    · simp [label,qmem] at res
      exact (h c (by simp) q qmem).trans res
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by simpa [label,qmem] using res)

theorem answerAt_correct (u : Address) (black : List Component)
    (h : invariant u black) (p : Query) (a : Answer) (out : answerAt u black p = some a) :
    a.query = p ∧ a.ancestor = lca p.1 p.2 := by
  unfold answerAt at out
  by_cases h₁ : u = p.1
  · rw [if_pos h₁] at out
    cases lab : label p.2 black with
    | none => simp [lab] at out
    | some res =>
      simp [lab] at out
      subst a
      exact ⟨rfl, (label_correct u p.2 black h res lab).symm.trans (congrArg (fun z => lca z p.2) h₁)⟩
  · rw [if_neg h₁] at out
    by_cases h₂ : u = p.2
    · rw [if_pos h₂] at out
      cases lab : label p.1 black with
      | none => simp [lab] at out
      | some res =>
        simp [lab] at out
        subst a
        exact ⟨rfl, (label_correct u p.1 black h res lab).symm.trans
          ((congrArg (fun z => lca z p.1) h₂).trans (lca_comm _ _))⟩
    · simp [h₂] at out

/- Both routines return the newly black vertices and the answers emitted.
An ordered child walk returns its entire component; the parent absorbs it
before visiting the next child, exactly as with UNION and the ancestor write. -/
mutual
  def walk (queries : List Query) (u : Address) (outer : List Component) :
      Tree → List Address × List Answer
    | .node children =>
      let (visited, answers) := walkChildren queries u outer 0 [] children
      let done := ⟨u,u::visited⟩ :: outer
      (u::visited, answers ++ queries.filterMap (answerAt u done))
  termination_by t => sizeOf t
  decreasing_by simp_wf

  def walkChildren (queries : List Query) (u : Address) (outer : List Component)
      (i : ℕ) (previous : List Address) :
      List Tree → List Address × List Answer
    | [] => (previous,[])
    | t :: ts =>
      let first := walk queries (u++[i]) (⟨u,previous⟩::outer) t
      let rest := walkChildren queries u outer (i+1) (previous++first.1) ts
      (rest.1,first.2++rest.2)
  termination_by ts => sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

def offline (t : Tree) (qs : List Query) : List Answer := (walk qs [] [] t).2

def PrefixBound (u : Address) (outer : List Component) : Prop :=
  ∀ tail, invariant (u++tail) outer

def Prior (u : Address) (i : ℕ) (ps : List Address) : Prop :=
  ∀ p ∈ ps, ∃ d rest, d < i ∧ p = u ++ d :: rest

def Correct (queries : List Query) (as : List Answer) : Prop :=
  ∀ a ∈ as, a.query ∈ queries ∧ a.ancestor = lca a.query.1 a.query.2

theorem lca_self_ancestor (p q : Address) : lca p (p++q) = p := by
  simpa using lca_prefix p [] q

theorem child_context (u : Address) (i : ℕ) (ps : List Address) (outer : List Component)
    (prior : Prior u i ps) (out : PrefixBound u outer) :
    PrefixBound (u++[i]) (⟨u,ps⟩ :: outer) := by
  intro path c hc p hm
  rcases List.mem_cons.mp hc with rfl | hc
  · obtain ⟨j,rest,lt,rfl⟩ := prior p hm
    simp [List.append_assoc,lca_prefix,lca,Nat.ne_of_gt lt]
  · simpa [List.append_assoc] using out (i::path) c hc p hm

mutual
  theorem walk_correct (qs : List Query) (u : Address) (outer : List Component)
      (t : Tree) (valid : PrefixBound u outer) :
      (∀ p ∈ (walk qs u outer t).1, IsPrefix u p) ∧ Correct qs (walk qs u outer t).2 := by
    cases ht : t with
    | node ts =>
      have validPrior : Prior u 0 [] := by simp [Prior]
      obtain ⟨pv, sound⟩ := walkChildren_correct qs u outer 0 [] ts valid validPrior
      rw [walk]
      dsimp only
      constructor
      · intro p pm
        rcases List.mem_cons.mp pm with rfl | hp
        · exact ⟨[],by simp⟩
        · obtain ⟨d,tail,_,e⟩ := pv p hp
          exact ⟨d::tail,e⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact sound _ ha
        · obtain ⟨p,hp,ha⟩ := List.mem_filterMap.mp ha
          have inv : invariant u (⟨u,u::(walkChildren qs u outer 0 [] ts).1⟩::outer) := by
            intro c hc q hq
            rcases List.mem_cons.mp hc with rfl | hc
            · rcases List.mem_cons.mp hq with rfl | hq
              · simpa using lca_self_ancestor q []
              · obtain ⟨d,tail,_,rfl⟩ := pv q hq
                exact lca_self_ancestor _ _
            · simpa using valid [] c hc q hq
          obtain ⟨eq,aEq⟩ := answerAt_correct u _ inv p a ha
          exact ⟨eq ▸ hp, by simpa [eq] using aEq⟩
  termination_by sizeOf t
  decreasing_by simp_all

  theorem walkChildren_correct (qs : List Query) (u : Address) (outer : List Component)
      (i : ℕ) (ps : List Address) (ts : List Tree) (valid : PrefixBound u outer)
      (prior : Prior u i ps) :
      Prior u (i+ts.length) (walkChildren qs u outer i ps ts).1 ∧
        Correct qs (walkChildren qs u outer i ps ts).2 := by
    cases ht : ts with
    | nil => simpa [walkChildren,Correct] using prior
    | cons t ts =>
      have ctx := child_context u i ps outer prior valid
      let first := walk qs (u++[i]) (⟨u,ps⟩::outer) t
      have ⟨visited,correct⟩ := walk_correct qs (u++[i]) (⟨u,ps⟩::outer) t ctx
      have pp : Prior u (i+1) (ps++first.1) := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨d,a,lt,eq⟩ := prior p hp
          exact ⟨d,a,by omega,eq⟩
        · obtain ⟨tail,eq⟩ := visited p hp
          exact ⟨i,tail,Nat.lt_succ_self _,by simpa [List.append_assoc] using eq⟩
      have ⟨nv,nc⟩ := walkChildren_correct qs u outer (i+1) (ps++first.1) ts valid pp
      rw [walkChildren]
      dsimp only
      refine ⟨?_,?_⟩
      · have eq : i+1+ts.length = i+(t::ts).length := by simp; omega
        rw [← eq]
        exact nv
      · intro a ha
        exact (List.mem_append.mp ha).elim (correct a) (nc a)
  termination_by sizeOf ts
  decreasing_by all_goals simp_all <;> omega
end

theorem offline_correct (t : Tree) (qs : List Query) : Correct qs (offline t qs) :=
  (walk_correct qs [] [] t (by simp [PrefixBound,invariant])).2

end CLRS.DisjointSets.LCA
