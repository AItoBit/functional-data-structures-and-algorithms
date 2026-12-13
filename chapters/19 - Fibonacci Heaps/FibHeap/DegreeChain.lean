import FibHeap.CoreConsolidate
import FibHeap.Updates

namespace CLRS.FibHeap.DegreeChain

/-- A chain with n+1 vertices, distinct identifiers, and increasing
keys from the root to its leaf. -/
def chain : ℕ → Tree ℤ
  | 0 => .node 0 0 false []
  | n+1 => .node (3*(n+1)) (-(n+1 : ℤ)) false [chain n]

@[simp] theorem chain_key (n : ℕ) : (chain n).key = -(n : ℤ) := by
  cases n <;> simp [chain,Tree.key]

@[simp] theorem chain_unmark (n : ℕ) : (chain n).withMark false = chain n := by
  cases n <;> rfl

@[simp] theorem chain_degree (n : ℕ) : (chain (n+1)).degree = 1 := rfl

def height : Tree α → ℕ
  | .node _ _ _ [] => 0
  | .node _ _ _ (c::cs) =>
    1 + ((c::cs).attach.map fun v => height v.1).foldl max 0
termination_by p => sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem v.2) (by simp_wf)

theorem chain_height (n : ℕ) : height (chain n) = n := by
  induction n with
  | zero => simp [chain,height]
  | succ n ih => simp [chain,height,ih,Nat.add_comm,List.attach_cons]

/-- Temporary roots used to consolidate the new root and the old chain. -/
def newRoot (n : ℕ) : Tree ℤ := .node (3*(n+1)) (-(n+1 : ℤ)) false []
def dummyChild (n : ℕ) : Tree ℤ := .node (3*n+1) 1 false []
def dummyMin (n : ℕ) : Tree ℤ := .node (3*n+2) (-(n+2 : ℤ)) false []

def linked (n : ℕ) : Tree ℤ :=
  .node (3*(n+1)) (-(n+1 : ℤ)) false [chain n,dummyChild n]

-- A new tree of degree one first forms from the two singleton roots.
theorem singleton_link (n : ℕ) :
    (dummyChild n).link (newRoot n) =
      .node (3*(n+1)) (-(n+1 : ℤ)) false [dummyChild n] := by
  have h : ¬ (1 : ℤ) ≤ -(n+1 : ℤ) := by omega
  simp only [Tree.link,newRoot,dummyChild,Tree.key,if_neg h]
  rfl

theorem link_chain (n : ℕ) :
    ((dummyChild n).link (newRoot n)).link (chain n) = linked n := by
  rw [singleton_link]
  have h : (-(n+1 : ℤ)) ≤ (chain n).key := by rw [chain_key]; omega
  have hh : (Tree.node (3*(n+1)) (-(n+1 : ℤ)) false [dummyChild n]).key ≤ (chain n).key := h
  rw [Tree.link, if_pos hh]
  simp only [Tree.attach,Tree.id,Tree.marked,Tree.children,Tree.key,chain_unmark,linked]

/-- For a nontrivial old chain, placing the three retained roots in the
degree table causes exactly two links. -/
theorem extend_table (n : ℕ) :
    (Consolidation.place (dummyChild (n+1))
      (Consolidation.place (chain (n+1))
        (Consolidation.place (newRoot (n+1)) []).1).1) =
      ([linked (n+1)],2) := by
  have dx : (newRoot (n+1)).degree = 0 := rfl
  have dy : (dummyChild (n+1)).degree = 0 := rfl
  have dz : ((dummyChild (n+1)).link (newRoot (n+1))).degree = 1 :=
    Tree.link_degree _ _ (by rw [dx,dy])
  simp [Consolidation.place,dx,dy,dz,link_chain]

/-- Deleting the temporary leaf under the new root leaves a longer chain.
This uses the chapter's decrease-to-minimum method before extraction. -/
theorem decrease_dummy (n : ℕ) :
    (Updates.decrease (-(n+2 : ℤ)) 0 [1] [linked n]).map Prod.fst =
      some [chain (n+1),.node (3*n+1) (-(n+2 : ℤ)) false []] := by
  have h1 : (-2 : ℤ) + -(n : ℤ) ≤ 1 := by omega
  have h2 : (-2 : ℤ) + -(n : ℤ) < -1 + -(n : ℤ) := by omega
  have q : ∀ a b : Tree ℤ, [a,b][1]? = some b := by intros; rfl
  have raw : Updates.decreasePath (-(n+2 : ℤ)) true [1] (linked n) =
      some ⟨chain (n+1),[.node (3*n+1) (-(n+2 : ℤ)) false []],false,1⟩ := by
    simp [Updates.decreasePath,Updates.afterLoss,Updates.replaceAt,
      Updates.unmark,linked,chain,dummyChild,Tree.key,Tree.id,Tree.children,Tree.withMark,h1,h2,q]
  unfold Updates.decrease
  change ((Updates.decreasePath (-(n+2 : ℤ)) true [1] (linked n)).bind
    (fun edit => some (Updates.replaceAt [linked n] 0 [edit.tree] ++ edit.detached,edit.cuts))).map Prod.fst = _
  rw [raw]
  rfl

inductive Command where
  | insert (id : ℕ) (key : ℤ)
  | extract
  | decrease (key : ℤ) (root : ℕ) (path : List ℕ)

/-- Interpret insertions and extractions using the heap implementation and
decreases using its cascading-cut implementation. -/
def execute (h : Heap ℤ) : Command → Option (Heap ℤ)
  | .insert i k => some (h.insert i k)
  | .extract => h.extractMin.map Prod.snd
  | .decrease k root path =>
    (Updates.decrease k root path h.roots).map (fun p => Heap.pack p.1)

def run (h : Heap ℤ) : List Command → Option (Heap ℤ)
  | [] => some h
  | c::cs => (execute h c).bind (run · cs)

@[simp] theorem run_append (h : Heap ℤ) (a b : List Command) :
    run h (a++b) = (run h a).bind (run · b) := by
  induction a generalizing h with
  | nil => simp [run]
  | cons c cs ih => cases e : execute h c <;> simp [run,e,ih]

def extend (n : ℕ) : List Command :=
  [.insert (3*(n+1)) (-(n+1 : ℤ)),
   .insert (3*n+1) 1,
   .insert (3*n+2) (-(n+2 : ℤ)),
   .extract, .decrease (-(n+2 : ℤ)) 0 [1], .extract]

theorem inserted_roots (n : ℕ) :
    (((Heap.singletonTree (chain n)).insert (3*(n+1)) (-(n+1 : ℤ))).insert (3*n+1) 1).insert
      (3*n+2) (-(n+2 : ℤ)) =
    some (dummyMin n, (Roots.single (newRoot n)).cat
      ((Roots.single (chain n)).cat (Roots.single (dummyChild n)))) := by
  have h1 : ¬ (chain n).key ≤ -(n+1 : ℤ) := by rw [chain_key]; omega
  have h2 : (-(n+1 : ℤ)) ≤ 1 := by omega
  have h3 : ¬ (-(n+1 : ℤ)) ≤ -(n+2 : ℤ) := by omega
  simp only [Tree.key] at h1
  simp only [Heap.insert,Heap.singletonTree,Heap.meld,Roots.cat,Tree.key,
    newRoot,dummyChild,dummyMin,if_neg h1,if_pos h2,if_neg h3]

theorem first_extract (n : ℕ) :
    Heap.extractMin (some ⟨dummyMin (n+1), (Roots.single (newRoot (n+1))).cat
      ((Roots.single (chain (n+1))).cat (Roots.single (dummyChild (n+1))))⟩) =
    some (dummyMin (n+1),Heap.singletonTree (linked (n+1))) := by
  have eq : (Consolidation.run [newRoot (n+1),chain (n+1),dummyChild (n+1)] []).1 =
      [linked (n+1)] := congrArg Prod.fst (extend_table n)
  simp only [Heap.extractMin,Heap.extractWithWork,dummyMin,Tree.children,Roots.prepend_eq,
    Roots.flatten_cat,Roots.flatten,List.singleton_append,List.append_nil,Option.map_some]
  rw [eq]
  rfl

theorem perform_decrease (n : ℕ) :
    execute (Heap.singletonTree (linked n)) (.decrease (-(n+2 : ℤ)) 0 [1]) =
    some (Heap.pack [chain (n+1),.node (3*n+1) (-(n+2 : ℤ)) false []]) := by
  change ((Updates.decrease (-(n+2 : ℤ)) 0 [1] [linked n]).map (fun p => Heap.pack p.1)) = _
  simpa only [Option.map_map,Function.comp_def,Option.map_some] using
    congrArg (Option.map Heap.pack) (decrease_dummy n)

theorem final_extract (n : ℕ) :
    (Heap.pack [chain (n+1),.node (3*n+1) (-(n+2 : ℤ)) false []]).extractMin =
      some (.node (3*n+1) (-(n+2 : ℤ)) false [], Heap.singletonTree (chain (n+1))) := by
  have h : ¬ (chain (n+1)).key ≤ -(n+2 : ℤ) := by rw [chain_key]; omega
  simp only [Tree.key] at h
  simp only [Heap.pack,Heap.singletonTree,Heap.meld,Heap.empty,Tree.key,if_neg h,Roots.cat,
    Heap.extractMin,Heap.extractWithWork,Roots.prepend,Tree.children,
    Consolidation.run,Consolidation.place,Option.map_some]
  rfl

theorem extend_spec (n : ℕ) :
    run (Heap.singletonTree (chain (n+1))) (extend (n+1)) =
      some (Heap.singletonTree (chain (n+2))) := by
  simp only [extend,run,execute,Option.some_bind]
  rw [inserted_roots,first_extract]
  change (execute (Heap.singletonTree (linked (n+1)))
    (.decrease (-(((n+1 : ℕ) : ℤ)+2)) 0 [1])).bind
      (fun a => (a.extractMin.map Prod.snd).bind some) = _
  rw [perform_decrease]
  change ((Heap.pack [chain (n+1+1),.node (3*(n+1)+1) (-(((n+1 : ℕ) : ℤ)+2)) false []]).extractMin.map Prod.snd).bind some = _
  rw [final_extract]
  rfl

def program : ℕ → List Command
  | 0 => [.insert 0 0]
  | 1 => [.insert 0 0,.insert 3 (-1),.insert 2 (-2),.extract]
  | n+2 => program (n+1) ++ extend (n+1)

theorem program_spec (n : ℕ) : run Heap.empty (program n) = some (Heap.singletonTree (chain n)) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih =>
    rw [program,run_append,ih,Option.some_bind]
    exact extend_spec n

end CLRS.FibHeap.DegreeChain
