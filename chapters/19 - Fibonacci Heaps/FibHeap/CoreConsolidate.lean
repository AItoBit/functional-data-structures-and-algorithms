import FibHeap.Core

namespace CLRS.FibHeap

namespace Tree

def attach (parent child : Tree α) : Tree α :=
  .node parent.id parent.key parent.marked (child.withMark false :: parent.children)

def link [LinearOrder α] (a b : Tree α) : Tree α :=
  if a.key ≤ b.key then a.attach b else b.attach a

theorem attach_keys (a b : Tree α) : (a.attach b).keys.Perm (a.keys ++ b.keys) := by
  cases a with
  | node i k m cs =>
    simpa [attach, id, key, marked, children, keys, forestKeys] using
      (List.perm_append_comm (l₁ := b.keys) (l₂ := forestKeys cs)).cons k

theorem link_keys [LinearOrder α] (a b : Tree α) :
    (a.link b).keys.Perm (a.keys ++ b.keys) := by
  unfold link
  split
  · exact attach_keys _ _
  · exact (attach_keys _ _).trans List.perm_append_comm

theorem attach_marks (a b : Tree α) : (a.attach b).marks ≤ a.marks + b.marks := by
  cases a with
  | node i k m cs =>
    have h := marks_unmark_le b
    simp [attach, id, key, marked, children, marks, forestMarks]
    omega

theorem link_marks [LinearOrder α] (a b : Tree α) :
    (a.link b).marks ≤ a.marks + b.marks := by
  unfold link
  split
  · exact attach_marks _ _
  · simpa [Nat.add_comm] using attach_marks b a

theorem attach_degree (a b : Tree α) : (a.attach b).degree = a.degree + 1 := rfl

theorem link_degree [LinearOrder α] (a b : Tree α) (h : a.degree = b.degree) :
    (a.link b).degree = a.degree + 1 := by
  unfold link
  split
  · exact attach_degree _ _
  · exact (attach_degree _ _).trans (congrArg (· + 1) h.symm)

theorem attach_ordered [Preorder α] (a b : Tree α) (ha : a.Ordered) (hb : b.Ordered)
    (h : a.key ≤ b.key) : (a.attach b).Ordered := by
  cases ha with
  | node sub le =>
    apply Ordered.node
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ordered_withMark _ _ hb
      · exact sub c hc
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      · exact le c hc

theorem link_ordered [LinearOrder α] (a b : Tree α) (ha : a.Ordered) (hb : b.Ordered) :
    (a.link b).Ordered := by
  unfold link
  split
  · exact attach_ordered _ _ ha hb ‹_›
  · exact attach_ordered _ _ hb ha (le_of_not_ge ‹_›)

end Tree

namespace Consolidation

/-- A degree table, represented by its occupied entries in ascending
degree order. Placing a root performs all collisions, clearing a slot for
each link and carrying the parent to the next degree. The second result
counts links. -/
def place [LinearOrder α] (x : Tree α) : List (Tree α) → List (Tree α) × ℕ
  | [] => ([x],0)
  | y :: ys =>
    if x.degree < y.degree then (x :: y :: ys,0)
    else if y.degree < x.degree then
      let out := place x ys
      (y :: out.1,out.2)
    else
      let out := place (x.link y) ys
      (out.1,out.2+1)

theorem place_keys [LinearOrder α] (x : Tree α) (ys : List (Tree α)) :
    (Tree.forestKeys (place x ys).1).Perm (Tree.forestKeys (x::ys)) := by
  induction ys generalizing x with
  | nil => simp [place]
  | cons y ys ih =>
    unfold place
    split
    · exact .refl _
    · split
      · simp only [Tree.forestKeys]
        exact ((ih x).append_left y.keys).trans
          (by simp only [Tree.forestKeys, List.append_assoc]
              simpa only [List.append_assoc] using
                (List.perm_append_comm (l₁ := y.keys) (l₂ := x.keys)).append_right (Tree.forestKeys ys))
      · exact (ih (x.link y)).trans (by
          simp only [Tree.forestKeys]
          simpa only [List.append_assoc] using (Tree.link_keys x y).append_right
            (Tree.forestKeys ys))

theorem place_marks [LinearOrder α] (x : Tree α) (ys : List (Tree α)) :
    Tree.forestMarks (place x ys).1 ≤ Tree.forestMarks (x::ys) := by
  induction ys generalizing x with
  | nil => simp [place]
  | cons y ys ih =>
    unfold place
    split
    · exact Nat.le_refl _
    · split
      · have h := ih x
        simp only [Tree.forestMarks] at h ⊢
        omega
      · have h := ih (x.link y)
        have hl := Tree.link_marks x y
        simp only [Tree.forestMarks] at h ⊢
        omega

theorem place_count [LinearOrder α] (x : Tree α) (ys : List (Tree α)) :
    (place x ys).1.length + (place x ys).2 = ys.length + 1 := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    unfold place
    split
    · simp
    · split
      · have h := ih x
        simp only [List.length_cons]
        omega
      · have h := ih (x.link y)
        simp only [List.length_cons]
        omega

theorem place_order [LinearOrder α] (x : Tree α) (ys : List (Tree α))
    (hx : x.Ordered) (hy : ∀ y ∈ ys, Tree.Ordered y) :
    ∀ z ∈ (place x ys).1, Tree.Ordered z := by
  induction ys generalizing x with
  | nil => simpa [place] using hx
  | cons y ys ih =>
    have o := hy y List.mem_cons_self
    have tail : ∀ y ∈ ys, Tree.Ordered y := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    unfold place
    split
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hx) (hy z)
    · split
      · intro z hz
        exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ o) (ih x hx tail z)
      · exact ih (x.link y) (Tree.link_ordered x y hx o) tail

theorem place_above [LinearOrder α] (x : Tree α) (ys : List (Tree α)) (d : ℕ)
    (hx : d ≤ x.degree) (hy : ∀ z ∈ ys, d ≤ Tree.degree z) :
    ∀ z ∈ (place x ys).1, d ≤ Tree.degree z := by
  induction ys generalizing x with
  | nil => simpa [place] using hx
  | cons y ys ih =>
    have ylo := hy y List.mem_cons_self
    have tail : ∀ z ∈ ys, d ≤ Tree.degree z := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    unfold place
    split
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hx) (hy z)
    · rename_i hxy
      split
      · intro z hz
        exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ ylo) (ih x hx tail z)
      · rename_i hyx
        have eq : x.degree = y.degree := by omega
        exact ih (x.link y) (by rw [Tree.link_degree _ _ eq]; omega) tail

theorem place_sorted [LinearOrder α] (x : Tree α) (ys : List (Tree α))
    (h : ys.Pairwise fun s t => s.degree < t.degree) :
    (place x ys).1.Pairwise fun s t => s.degree < t.degree := by
  induction ys generalizing x with
  | nil => simp [place]
  | cons y ys ih =>
    obtain ⟨cross,sorted⟩ := List.pairwise_cons.mp h
    unfold place
    split
    · rename_i lt
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ lt)
        (fun hz => lt.trans (cross z hz))
    · split
      · rename_i lt
        refine List.pairwise_cons.mpr ⟨?_,ih x sorted⟩
        intro z hz
        exact place_above x ys (y.degree+1) lt (fun z hz => cross z hz) z hz
      · exact ih (x.link y) sorted

/-- Process the remaining roots and record the accumulated link count. -/
def run [LinearOrder α] : List (Tree α) → List (Tree α) → List (Tree α) × ℕ
  | [], table => (table,0)
  | x :: xs, table =>
    let step := place x table
    let out := run xs step.1
    (out.1,step.2+out.2)

theorem run_keys [LinearOrder α] (xs table : List (Tree α)) :
    (Tree.forestKeys (run xs table).1).Perm (Tree.forestKeys (xs ++ table)) := by
  induction xs generalizing table with
  | nil => exact .refl _
  | cons x xs ih =>
    refine (ih (place x table).1).trans ?_
    simp only [Tree.forestKeys_eq, List.flatMap_append, List.flatMap_cons] at *
    have hp := (place_keys x table).append_left (xs.flatMap Tree.keys)
    simp only [Tree.forestKeys_eq, List.flatMap_cons] at hp
    exact hp.trans (by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := xs.flatMap Tree.keys) (l₂ := x.keys)).append_right
          (table.flatMap Tree.keys))

theorem run_marks [LinearOrder α] (xs table : List (Tree α)) :
    Tree.forestMarks (run xs table).1 ≤ Tree.forestMarks (xs ++ table) := by
  induction xs generalizing table with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ho := ih (place x table).1
    have hp := place_marks x table
    simp only [Tree.forestMarks_eq, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ho hp ⊢
    simp only [run]
    omega

theorem run_count [LinearOrder α] (xs table : List (Tree α)) :
    (run xs table).1.length + (run xs table).2 = xs.length + table.length := by
  induction xs generalizing table with
  | nil => simp [run]
  | cons x xs ih =>
    have hr := ih (place x table).1
    have hp := place_count x table
    simp only [run,List.length_cons]
    omega

theorem run_order [LinearOrder α] (xs table : List (Tree α))
    (hx : ∀ t ∈ xs, Tree.Ordered t) (ht : ∀ t ∈ table, Tree.Ordered t) :
    ∀ t ∈ (run xs table).1, Tree.Ordered t := by
  induction xs generalizing table with
  | nil => exact ht
  | cons x xs ih =>
    exact ih _ (fun t h => hx t (List.mem_cons_of_mem _ h))
      (place_order x table (hx x List.mem_cons_self) ht)

theorem run_sorted [LinearOrder α] (xs table : List (Tree α))
    (ht : table.Pairwise fun s t => s.degree < t.degree) :
    (run xs table).1.Pairwise fun s t => s.degree < t.degree := by
  induction xs generalizing table with
  | nil => exact ht
  | cons x xs ih => exact ih _ (place_sorted x table ht)

end Consolidation

namespace Heap

/-- Starting from the cached minimum, promote its children and consolidate
the surviving roots. The work component counts degree table operations
under the random-access slot model, plus promotion and minimum caching. -/
def extractWithWork [LinearOrder α] : Heap α → Option (Tree α × Heap α × ℕ)
  | none => none
  | some (z,r) =>
    let input := r.prepend z.children
    let out := Consolidation.run input []
    some (z,pack out.1, input.length + out.2 + out.1.length + z.degree + 1)

def extractMin [LinearOrder α] (h : Heap α) : Option (Tree α × Heap α) :=
  h.extractWithWork.map fun (t,h',_) => (t,h')

theorem extract_valid [LinearOrder α] (h out : Heap α) (z : Tree α) (hv : h.Valid)
    (ex : h.extractMin = some (z,out)) : out.Valid := by
  cases h with
  | none => simp [extractMin,extractWithWork] at ex
  | some h =>
    rcases h with ⟨p,r⟩
    simp only [extractMin,extractWithWork,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ex
    rcases ex with ⟨rfl,rfl⟩
    apply pack_valid
    apply Consolidation.run_order
    · intro t ht
      rw [Roots.prepend_eq,List.mem_append] at ht
      rcases ht with ht | ht
      · exact hv.2 t (List.mem_cons_of_mem _ ht)
      · have ho := hv.2 p List.mem_cons_self
        cases ho with
        | node h _ => exact h t ht
    · simp

theorem extract_spec [LinearOrder α] (h out : Heap α) (z : Tree α) (hv : h.Valid)
    (ex : h.extractMin = some (z,out)) :
    (∀ k ∈ h.keys, z.key ≤ k) ∧ h.keys.Perm (z.key :: out.keys) := by
  cases h with
  | none => simp [extractMin,extractWithWork] at ex
  | some h =>
    rcases h with ⟨p,r⟩
    simp only [extractMin,extractWithWork,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ex
    rcases ex with ⟨rfl,rfl⟩
    refine ⟨(minimum_spec _ hv _ rfl).2,?_⟩
    have hp := List.Perm.flatMap_right Tree.keys (pack_roots (Consolidation.run (r.prepend p.children) []).1)
    have hr := Consolidation.run_keys (r.prepend p.children) []
    simp only [List.append_nil,Tree.forestKeys_eq,Roots.prepend_eq,List.flatMap_append] at hr
    rw [Roots.prepend_eq] at hp
    have hperm := hp.trans hr
    cases p with
    | node id key m cs =>
      simp only [keys,roots,Tree.keys,Tree.children,Tree.key,Tree.forestKeys_eq,
        List.flatMap_cons, List.cons_append,Roots.prepend_eq] at *
      exact (List.perm_append_comm.trans hperm.symm).cons _

theorem extract_root_degrees [LinearOrder α] (h out : Heap α) (z : Tree α)
    (ex : h.extractMin = some (z,out)) : (out.roots.map Tree.degree).Nodup := by
  cases h with
  | none => simp [extractMin,extractWithWork] at ex
  | some h =>
    rcases h with ⟨p,r⟩
    simp only [extractMin,extractWithWork,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ex
    rcases ex with ⟨rfl,rfl⟩
    apply ((pack_roots _).map Tree.degree).nodup_iff.mpr
    apply List.Pairwise.imp (R := (· < ·)) (fun h => ne_of_lt h)
    apply List.pairwise_map.mpr
    exact Consolidation.run_sorted _ _ .nil

theorem extract_marks [LinearOrder α] (h out : Heap α) (z : Tree α)
    (ex : h.extractMin = some (z,out)) : out.marks ≤ h.marks := by
  cases h with
  | none => simp [extractMin,extractWithWork] at ex
  | some h =>
    rcases h with ⟨p,r⟩
    simp only [extractMin,extractWithWork,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ex
    rcases ex with ⟨rfl,rfl⟩
    have hp := ((pack_roots (Consolidation.run (r.prepend p.children) []).1).map Tree.marks).sum_eq
    have hr := Consolidation.run_marks (r.prepend p.children) []
    simp only [List.append_nil,Tree.forestMarks_eq,Roots.prepend_eq,List.map_append,List.sum_append] at hr
    cases p with
    | node id key m cs =>
      simp only [marks,roots,Tree.marks,Tree.children,Tree.forestMarks_eq,List.map_cons,List.sum_cons,Roots.prepend_eq] at *
      omega

theorem extract_amortized [LinearOrder α] (h out : Heap α) (z : Tree α) (work D : ℕ)
    (ex : h.extractWithWork = some (z,out,work)) (hr : out.roots.length ≤ D+1) :
    work + 2*out.potential ≤ 2*h.potential + (3*z.degree+2*D+2) := by
  have em : out.marks ≤ h.marks := extract_marks h out z (by simp [extractMin,ex])
  cases h with
  | none => simp [extractWithWork] at ex
  | some h =>
    rcases h with ⟨p,r⟩
    simp only [extractWithWork,Option.some.injEq,Prod.mk.injEq] at ex
    rcases ex with ⟨rfl,rfl,rfl⟩
    have hc := Consolidation.run_count (r.prepend p.children) []
    simp only [List.length_nil,Nat.add_zero,Roots.prepend_eq,List.length_append] at hc
    simp only [potential,roots,List.length_cons,Roots.prepend_eq,List.length_append] at *
    unfold Tree.degree at *
    omega

end Heap
end CLRS.FibHeap
