import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace CLRS.ApproximationAlgorithms.IncidentTree

variable {V E R : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def Incident (ends : E → V × V) (v : V) (e : E) : Prop :=
  v=(ends e).1 ∨ v=(ends e).2

def weight (w : E → R) (G : Finset E) : R := ∑ e ∈ G, w e

def selected (pick : V → Option E) : Finset E :=
  Finset.univ.filter fun e => ∃ v, pick v = some e

def vertexValue (w : E → R) (pick : V → Option E) (v : V) : R :=
  (pick v).elim 0 w

/-- At most the two endpoints can nominate a given edge. -/
theorem nominations_at_most_two (ends : E → V × V) (pick : V → Option E)
    (incident : ∀ v e, pick v=some e → Incident ends v e) (e : E) :
    (Finset.univ.filter (fun v => pick v=some e)).card ≤ 2 := by
  have sub : (Finset.univ.filter (fun v => pick v=some e)) ⊆ {(ends e).1,(ends e).2} := by
    intro v hv
    simpa [Incident] using incident v e (Finset.mem_filter.mp hv).2
  exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem nominations_weight_bound (ends : E → V × V) (w : E → R) (pick : V → Option E)
    (incident : ∀ v e, pick v=some e → Incident ends v e) (nonneg : ∀ e ∈ selected pick, 0 ≤ w e) :
    (∑ v, vertexValue w pick v) ≤ 2*weight w (selected pick) := by
  have identity (v : V) :
      vertexValue w pick v = ∑ e ∈ selected pick, if pick v=some e then w e else 0 := by
    cases h : pick v with
    | none => simp [vertexValue,h]
    | some e =>
      have he : e ∈ selected pick := Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,h⟩
      simp [vertexValue,h,Finset.sum_ite_eq,he]
  simp_rw [identity]
  rw [Finset.sum_comm,weight,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h : ((Finset.univ.filter (fun v => pick v=some e)).card : R) ≤ 2 := by
    exact_mod_cast nominations_at_most_two ends pick incident e
  exact mul_le_mul_of_nonneg_right h (nonneg e he)

/-- A rooted spanning tree charges each tree edge to its own child.
The certificate is expressed as an injective map from tree edges to incident
vertices, avoiding a choice of traversal order. -/
theorem maximum_tree_charge (ends : E → V × V) (w : E → R) (pick : V → Option E)
    (T : Finset E) (child : E → V) (injective : Set.InjOn child T)
    (incident : ∀ v e, pick v=some e → Incident ends v e)
    (nonneg : ∀ e ∈ selected pick, 0 ≤ w e)
    (treeIncident : ∀ e ∈ T, Incident ends (child e) e)
    (maxIncident : ∀ e ∈ T, ∀ v, Incident ends v e → w e ≤ vertexValue w pick v) :
    weight w T ≤ 2*weight w (selected pick) := by
  have val_nonneg (v : V) : 0 ≤ vertexValue w pick v := by
    cases h : pick v with
    | none => simp [vertexValue,h]
    | some e =>
      simpa [vertexValue,h] using nonneg e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,h⟩)
  calc
    _ ≤ ∑ e ∈ T, vertexValue w pick (child e) :=
      Finset.sum_le_sum (fun e he => maxIncident e he _ (treeIncident e he))
    _ = ∑ v ∈ T.image child, vertexValue w pick v :=
      (Finset.sum_image (fun _ hx _ hy => injective hx hy)).symm
    _ ≤ ∑ v, vertexValue w pick v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => val_nonneg v)
    _ ≤ _ := nominations_weight_bound ends w pick incident nonneg

/-- A singleton-cut exchange certificate supplies an incident tree edge that
can be replaced while staying among the comparison trees. -/
theorem unique_max_incident_forced (ends : E → V × V) (w : E → R)
    (G T : Finset E) (tree : Finset E → Prop)
    (optimal : ∀ A ⊆ G, tree A → weight w A ≤ weight w T) (sub : T ⊆ G)
    {v : V} {e : E} (eg : e ∈ G) (inc : Incident ends v e)
    (strict : ∀ f ∈ G, Incident ends v f → f≠e → w f < w e)
    (exchange : e ∉ T → ∃ f ∈ T, Incident ends v f ∧ tree (insert e (T.erase f))) :
    e ∈ T := by
  by_contra absent
  obtain ⟨f,ft,fi,swap⟩ := exchange absent
  have sg : insert e (T.erase f) ⊆ G :=
    Finset.insert_subset_iff.mpr ⟨eg,(Finset.erase_subset _ _).trans sub⟩
  have no : e ∉ T.erase f := fun h => absent (Finset.mem_of_mem_erase h)
  have bound := optimal _ sg swap
  have old : (∑ j ∈ T.erase f,w j) + w f = weight w T :=
    Finset.sum_erase_add _ _ ft
  have lt := strict f (sub ft) fi (fun e => absent (e ▸ ft))
  rw [weight,Finset.sum_insert no] at bound
  linarith

section Executable

variable {n k : ℕ}

abbrev EdgeId (k : ℕ) := Fin k
abbrev Vertex (n : ℕ) := Fin n
abbrev Nominations (n k : ℕ) := Vector (Option (EdgeId k)) n

variable (ends : EdgeId k → Vertex n × Vertex n) (w : EdgeId k → R)

def nominate (w : EdgeId k → R) (old : Option (EdgeId k)) (e : EdgeId k) : Option (EdgeId k) :=
  match old with
  | none => some e
  | some f => some (if w e ≤ w f then f else e)

def lookup (state : Nominations n k) (v : Vertex n) : Option (EdgeId k) :=
  state[v.val]'v.isLt

def updateNomination (w : EdgeId k → R) (state : Nominations n k)
    (v : Vertex n) (e : EdgeId k) : Nominations n k :=
  state.set v.val (nominate w (lookup state v) e) v.isLt

def scanEdge (state : Nominations n k) (e : EdgeId k) : Nominations n k :=
  updateNomination w (updateNomination w state (ends e).1 e) (ends e).2 e

/-- The scan visits each input edge once and updates just its endpoints. -/
def bestIncident : Nominations n k :=
  (List.finRange k).foldl (scanEdge ends w) (Vector.replicate n none)

def bestChoice (v : Vertex n) : Option (EdgeId k) := lookup (bestIncident ends w) v

def status (ends : EdgeId k → Vertex n × Vertex n) (w : EdgeId k → R)
    (q : Nominations n k) (processed : List (EdgeId k)) : Prop :=
  (∀ v e, lookup q v=some e → e ∈ processed ∧ Incident ends v e) ∧
  (∀ v e, e ∈ processed → Incident ends v e →
    ∃ f, lookup q v=some f ∧ w e ≤ w f)

theorem lookup_update (state : Nominations n k) (v u : Vertex n) (e : EdgeId k) :
    lookup (updateNomination w state v e) u =
      if u=v then nominate w (lookup state v) e else lookup state u := by
  by_cases h : u=v
  · subst u
    simp [lookup,updateNomination]
  · have ne : v.val ≠ u.val := fun e => h (Fin.ext e.symm)
    simp [lookup,updateNomination,h,ne]

theorem nominate_spec (old : Option (EdgeId k)) (e : EdgeId k) :
    ∃ f, nominate w old e=some f ∧ (f=e ∨ old=some f) ∧ w e ≤ w f ∧
      ∀ g, old=some g → w g ≤ w f := by
  cases old with
  | none => exact ⟨e,rfl,Or.inl rfl,le_rfl,by simp⟩
  | some g =>
    by_cases h : w e ≤ w g
    · exact ⟨g,by simp [nominate,h],Or.inr rfl,h,fun f e => by cases e; exact le_rfl⟩
    · exact ⟨e,by simp [nominate,h],Or.inl rfl,le_rfl,fun f e => by
        cases e
        exact le_of_not_ge h⟩

theorem scanEdge_status {q : Nominations n k} {done : List (EdgeId k)} (e : EdgeId k)
    (h : status ends w q done) : status ends w (scanEdge ends w q e) (e::done) := by
  let l := (ends e).1
  let r := (ends e).2
  let first := updateNomination w q l e
  have midSound : ∀ v f, lookup first v=some f →
      (f ∈ done ∧ Incident ends v f) ∨ (f=e ∧ v=l) := by
    intro v f hf
    rw [show first=updateNomination w q l e from rfl,lookup_update] at hf
    by_cases vleft : v=l
    · subst v
      rw [if_pos rfl] at hf
      obtain ⟨g,hg,hg',_,_⟩ := nominate_spec w (lookup q l) e
      rw [hg] at hf
      obtain rfl := Option.some.inj hf
      exact hg'.elim (fun eq => Or.inr ⟨eq,rfl⟩) (fun done => Or.inl (h.1 _ _ done))
    · exact Or.inl (h.1 _ _ (by simpa [vleft] using hf))
  have midMax : ∀ v f, ((f∈done ∧ Incident ends v f) ∨ (f=e ∧ v=l)) →
      ∃ g, lookup first v=some g ∧ w f ≤ w g := by
    intro v f hf
    rw [show first=updateNomination w q l e from rfl,lookup_update]
    by_cases vleft : v=l
    · subst v
      rw [if_pos rfl]
      obtain ⟨g,hg,_,new,old⟩ := nominate_spec w (lookup q l) e
      refine ⟨g,hg,?_⟩
      rcases hf with ⟨ft,fi⟩ | ⟨rfl,_⟩
      · obtain ⟨d,hd,dw⟩ := h.2 _ _ ft fi
        exact dw.trans (old d hd)
      · exact new
    · rw [if_neg vleft]
      rcases hf with ⟨ft,fi⟩ | ⟨_,bad⟩
      · exact h.2 _ _ ft fi
      · exact (vleft bad).elim
  constructor
  · intro v f hf
    change lookup (updateNomination w first r e) v=some f at hf
    rw [lookup_update] at hf
    have oldLift (h' : (f ∈ done ∧ Incident ends v f) ∨ (f=e ∧ v=l)) :
        f ∈ e::done ∧ Incident ends v f := by
      rcases h' with ⟨hd,hi⟩ | ⟨rfl,hl⟩
      · exact ⟨List.mem_cons_of_mem _ hd,hi⟩
      · exact ⟨List.mem_cons_self,Or.inl hl⟩
    by_cases vr : v=r
    · subst v
      rw [if_pos rfl] at hf
      obtain ⟨g,hg,hg',_,_⟩ := nominate_spec w (lookup first r) e
      rw [hg] at hf
      obtain rfl := Option.some.inj hf
      rcases hg' with rfl | hm
      · exact ⟨List.mem_cons_self,Or.inr rfl⟩
      · exact oldLift (midSound _ _ hm)
    · exact oldLift (midSound _ _ (by simpa [vr] using hf))
  · intro v f mem inc
    change ∃ g, lookup (updateNomination w first r e) v=some g ∧ w f≤w g
    rw [lookup_update]
    by_cases vr : v=r
    · subst v
      rw [if_pos rfl]
      obtain ⟨g,hg,_,new,old⟩ := nominate_spec w (lookup first r) e
      refine ⟨g,hg,?_⟩
      rcases List.mem_cons.mp mem with rfl | fd
      · exact new
      · obtain ⟨d,hd,dw⟩ := midMax _ _ (Or.inl ⟨fd,inc⟩)
        exact dw.trans (old d hd)
    · rw [if_neg vr]
      apply midMax
      rcases List.mem_cons.mp mem with rfl | fd
      · exact Or.inr ⟨rfl,inc.resolve_right vr⟩
      · exact Or.inl ⟨fd,inc⟩

theorem scan_status (remaining : List (EdgeId k)) (q : Nominations n k) (done : List (EdgeId k))
    (h : status ends w q done) :
    status ends w (remaining.foldl (scanEdge ends w) q) (remaining.reverse++done) := by
  induction remaining generalizing q done with
  | nil => exact h
  | cons e es ih =>
    simpa only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (scanEdge ends w q e) (e::done) (scanEdge_status ends w e h)

theorem bestIncident_correct : status ends w (bestIncident ends w) (List.finRange k).reverse := by
  simpa [bestIncident] using scan_status ends w (List.finRange k) (Vector.replicate n none) []
    ⟨(by intro v e; simp [lookup]),(by simp)⟩

theorem bestChoice_incident {v : Vertex n} {e : EdgeId k}
    (h : bestChoice ends w v = some e) : Incident ends v e :=
  ((bestIncident_correct ends w).1 _ _ h).2

theorem bestChoice_maximal (e : EdgeId k) (v : Vertex n) (he : Incident ends v e) :
    w e ≤ vertexValue w (bestChoice ends w) v := by
  obtain ⟨f,option,cmp⟩ := (bestIncident_correct ends w).2 v e (by simp) he
  simpa [vertexValue,bestChoice,option] using cmp

/-- Mark nominated edge IDs, avoiding duplicate emission even when both
endpoints choose the same edge. -/
def mark (bits : Vector Bool k) (e : Option (EdgeId k)) : Vector Bool k :=
  match e with
  | none => bits
  | some i => bits.set i.val true i.isLt

def marked (bits : Vector Bool k) (i : EdgeId k) : Bool := bits[i.val]'i.isLt

theorem mark_spec (bits : Vector Bool k) (e : Option (EdgeId k)) (i : EdgeId k) :
    marked (mark bits e) i = true ↔ marked bits i = true ∨ e=some i := by
  cases e with
  | none => simp [mark]
  | some j =>
    by_cases h : i=j
    · subst j
      simp [mark,marked]
    · have ne : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
      simp [mark,marked,ne,Ne.symm h]

def markAll (pick : Vertex n → Option (EdgeId k)) (bits : Vector Bool k)
    (vs : List (Vertex n)) : Vector Bool k :=
  vs.foldl (fun old v => mark old (pick v)) bits

theorem markAll_spec (pick : Vertex n → Option (EdgeId k)) (bits : Vector Bool k)
    (vs : List (Vertex n)) (i : EdgeId k) :
    marked (markAll pick bits vs) i = true ↔
      marked bits i = true ∨ ∃ v ∈ vs, pick v=some i := by
  induction vs generalizing bits with
  | nil => simp [markAll]
  | cons v vs ih =>
    rw [markAll,List.foldl_cons,← markAll,ih,mark_spec]
    simp only [List.mem_cons,exists_eq_or_imp]
    tauto

def selectedEdges : List (EdgeId k) :=
  let q := bestIncident ends w
  let bits := markAll (lookup q) (Vector.replicate k false) (List.finRange n)
  (List.finRange k).filter (marked bits)

theorem selectedEdges_spec (i : EdgeId k) :
    i ∈ selectedEdges ends w ↔ i ∈ selected (bestChoice ends w) := by
  unfold selectedEdges
  simp only [List.mem_filter,List.mem_finRange,true_and]
  rw [markAll_spec]
  simp [selected, bestChoice, marked]

theorem selectedEdges_bound (T : Finset (EdgeId k)) (child : EdgeId k → Vertex n)
    (injective : Set.InjOn child T)
    (nonneg : ∀ i ∈ selected (bestChoice ends w), 0 ≤ w i)
    (incident : ∀ i ∈ T, Incident ends (child i) i) :
    weight w T ≤ 2*weight w (selectedEdges ends w).toFinset := by
  have eq : (selectedEdges ends w).toFinset = selected (bestChoice ends w) := by
    ext i
    simpa using selectedEdges_spec ends w i
  rw [eq]
  exact maximum_tree_charge ends w _ T child injective
    (fun _ _ => bestChoice_incident ends w) nonneg incident
    (fun i _ v => bestChoice_maximal ends w i v)

/-- Initialization and the vertex/edge scans use a linear number of indexed
operations, counting one constant-size edge update at each of its endpoints. -/
def scanBudget (n k : ℕ) : ℕ :=
  n+k+2*(List.finRange k).length+(List.finRange n).length+(List.finRange k).length

theorem scanBudget_eq (n k : ℕ) : scanBudget n k = 2*n+4*k := by
  simp only [scanBudget,List.length_finRange]
  omega

end Executable

/-- The factor-two weight inequality needs nonnegative weights. -/
theorem negative_weight_counterexample :
    ¬ weight (fun _ : Fin 1 => (-1 : ℤ)) Finset.univ ≤
      2*weight (fun _ : Fin 1 => (-1 : ℤ)) Finset.univ := by norm_num [weight]

private def pathEnds (i : Fin 3) : Fin 4 × Fin 4 :=
  (i.castSucc,i.succ)

private def pathEqualWeights (i : Fin 3) : ℤ := if i=1 then 3 else (i.val : ℤ)/2+1
private def pathStrictWeights (i : Fin 3) : ℤ := if i=1 then 1 else 3-(i.val : ℤ)/2

/-- On this four-vertex path every edge is nominated. -/
theorem path_all_selected :
    selectedEdges pathEnds pathEqualWeights = [0,1,2] := by decide

/-- On this path the middle spanning-tree edge is nominated by neither endpoint. -/
theorem path_middle_omitted :
    selectedEdges pathEnds pathStrictWeights = [0,2] := by decide

end CLRS.ApproximationAlgorithms.IncidentTree
