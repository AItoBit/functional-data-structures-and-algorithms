import GraphAlgorithms.BFSIndexed
import Mathlib.Data.List.FinRange

namespace CLRS.GraphAlgorithms.BFS.Diameter

abbrev Address := List ℕ

/-- Depth of the least common ancestor in the canonical root-path
representation of a rooted tree. -/
def common : Address → Address → ℕ
  | i::is, j::js => if i = j then common is js+1 else 0
  | _, _ => 0

theorem common_symm (a b : Address) : common a b = common b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons i is ih =>
    cases b with
    | nil => rfl
    | cons j js =>
      by_cases h : i = j
      · subst j
        simp [common,ih]
      · simp [common,h,Ne.symm h]

theorem common_le (a b : Address) : common a b ≤ a.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    cases b with
    | nil => exact Nat.zero_le _
    | cons j js =>
      by_cases e : i = j
      · exact by simpa [common,e] using Nat.succ_le_succ (ih js)
      · simp [common,e]

theorem common_triangle (a b c : Address) :
    min (common a b) (common b c) ≤ common a c := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp [common]
  | cons a as ih =>
    cases b with
    | nil => cases c <;> simp [common]
    | cons b bs =>
      cases c with
      | nil => simp [common]
      | cons c cs =>
        by_cases ea : a = b
        · by_cases ec : b = c
          · subst b
            subst c
            have := ih bs cs
            simp only [common,if_true,if_pos rfl]
            omega
          · simp [common,ea,ec]
        · simp [common,ea]

def treeDistance (a b : Address) : ℕ :=
  a.length + b.length - 2*common a b

theorem treeDistance_symm (a b : Address) : treeDistance a b = treeDistance b a := by
  simp [treeDistance,common_symm a b,Nat.add_comm]

/-- A four-point inequality for the common-prefix similarities. -/
theorem sum_common (a b c d : Address) :
    min (common a c + common b d) (common a d + common b c) ≤ common a b + common c d := by
  have one (a b c d : Address) (h : common a b ≤ common c d) :
      min (common a c + common b d) (common a d + common b c) ≤ common a b + common c d := by
    have t1 := common_triangle b a c
    have t2 := common_triangle a c b
    have t3 := common_triangle b a d
    have t4 := common_triangle a d b
    have t5 := common_triangle c a d
    have t6 := common_triangle c b d
    rw [common_symm b a] at t1 t3
    rw [common_symm c b] at t2 t6
    rw [common_symm d b] at t4
    rw [common_symm c a] at t5
    by_contra! no
    omega
  by_cases h : common a b ≤ common c d
  · exact one a b c d h
  · have hh : common c d ≤ common a b := by omega
    simpa [common_symm c a,common_symm d b,common_symm c b,common_symm d a,
      Nat.add_comm] using one c d a b hh

theorem fourPoint (a b c d : Address) :
    treeDistance a b + treeDistance c d ≤
      max (treeDistance a c + treeDistance b d) (treeDistance a d + treeDistance b c) := by
  have h := sum_common a b c d
  have l1 := common_le a b
  have l2 := common_le a c
  have l3 := common_le a d
  have l4 := common_le b c
  have l5 := common_le b d
  have l6 := common_le c d
  have r1 := common_le b a
  have r2 := common_le c a
  have r3 := common_le d a
  have r4 := common_le c b
  have r5 := common_le d b
  have r6 := common_le d c
  rw [common_symm b a] at r1
  rw [common_symm c a] at r2
  rw [common_symm d a] at r3
  rw [common_symm c b] at r4
  rw [common_symm d b] at r5
  rw [common_symm d c] at r6
  unfold treeDistance
  omega

/-- The first vertex in the deepest nonempty layer. -/
def deepest : List (List α) → Option (α × ℕ)
  | [] => none
  | xs :: xss =>
    match deepest xss with
    | none => xs.head?.map fun x => (x,0)
    | some (u,k) => some (u,k+1)

theorem deepest_spec (xss : List (List α)) :
    match deepest xss with
    | none => ∀ (j : ℕ) (ys : List α), xss[j]? = some ys → ys = []
    | some (u,k) =>
      (∃ ys, xss[k]? = some ys ∧ u ∈ ys) ∧
        ∀ (j : ℕ) (ys : List α), xss[j]? = some ys → ys ≠ [] → j ≤ k := by
  induction xss with
  | nil => simp [deepest]
  | cons xs xss ih =>
    cases h : deepest xss with
    | none =>
      rw [h] at ih
      cases xs with
      | nil =>
        simp only [deepest,h,List.head?_nil,Option.map_none]
        intro j ys e
        cases j with
        | zero => simpa using e.symm
        | succ j => exact ih j ys e
      | cons x xs =>
        simp only [deepest,h,List.head?_cons,Option.map_some]
        refine ⟨⟨x::xs,rfl,List.mem_cons_self⟩,?_⟩
        intro j ys e non
        cases j with
        | zero => exact le_rfl
        | succ j => exact (non (ih j ys e)).elim
    | some r =>
      obtain ⟨u,k⟩ := r
      rw [h] at ih
      simp only [deepest,h]
      obtain ⟨⟨ys,e,mem⟩,bound⟩ := ih
      refine ⟨⟨ys,e,mem⟩,?_⟩
      intro j ys e ne
      cases j with
      | zero => exact Nat.zero_le _
      | succ j => exact Nat.succ_le_succ (bound j ys e ne)

theorem indexedLayer_get (g : Adj n) (s : Fin n) (k j fuel : ℕ) (h : j < fuel) :
    (indexedLayers g fuel (indexedStage g s k))[j]? = some (indexedStage g s (k+j)).pending := by
  induction fuel generalizing k j with
  | zero => omega
  | succ fuel ih =>
    cases j with
    | zero => simp [indexedLayers]
    | succ j =>
      change (indexedLayers g fuel (indexedStage g s (k+1)))[j]? = _
      rw [ih (k+1) j (by omega),show k+1+j = k+(j+1) by omega]

@[simp] theorem indexedLayers_length (g : Adj n) (k : ℕ) (t : IndexedState n) :
    (indexedLayers g k t).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [indexedLayers,ih]

theorem distance_lt (g : Adj n) (s v : Fin n) (d : ℕ)
    (e : distance g s v = some d) : d < n := by
  obtain ⟨_,res,_⟩ := locate_sound v _ d e
  have := (List.getElem?_eq_some_iff.mp res).choose
  simpa [frontiers] using this

def sweep (g : Adj n) (s : Fin n) : Fin n :=
  ((deepest (indexedLayers g n (indexedBegin s))).map Prod.fst).getD s

theorem sweep_spec (g : Adj n) (s v : Fin n) (j : ℕ)
    (e : distance g s v = some j) :
    ∃ k, j ≤ k ∧ distance g s (sweep g s) = some k := by
  let ls := indexedLayers g n (indexedBegin s)
  have spec := deepest_spec ls
  have hj := distance_lt g s v j e
  have eg := indexedLayer_get g s 0 j n hj
  rw [Nat.zero_add] at eg
  have mv := (indexedStage_refines g s j).2 v |>.mpr
    ((active_iff g s v j).mpr ((distance_iff g s v j).mp e))
  cases h : deepest ls with
  | none =>
    rw [h] at spec
    have := spec j _ eg
    rw [this] at mv
    cases mv
  | some p =>
    obtain ⟨u,k⟩ := p
    have eq_sweep : sweep g s = u := by simp [sweep,show indexedLayers g n (indexedBegin s) = ls from rfl,h]
    rw [eq_sweep]
    rw [h] at spec
    obtain ⟨⟨ys,hd,mu⟩,bound⟩ := spec
    have hk : k < n := by
      have hh := (List.getElem?_eq_some_iff.mp hd).choose
      simpa [ls] using hh
    have real := indexedLayer_get g s 0 k n hk
    rw [Nat.zero_add] at real
    change ls[k]? = _ at real
    rw [hd,Option.some.injEq] at real
    have member := (indexedStage_refines g s k).2 u |>.mp (real ▸ mu)
    exact ⟨k,bound j _ eg (List.ne_nil_of_mem mv),
      (distance_iff g s u k).mpr ((active_iff g s u k).mp member)⟩

def twoSweeps (g : Adj n) (s : Fin n) : Fin n × Fin n :=
  let a := sweep g s
  (a,sweep g a)

/-- Two BFS sweeps suffice for a graph equipped with its rooted-tree
distance representation. The interface states explicitly how the
address metric must agree with the BFS metric. -/
theorem two_sweeps_correct (g : Adj n) (address : Fin n → Address) (s : Fin n)
    (metric : ∀ a b, distance g a b = some (treeDistance (address a) (address b))) :
    ∀ x y, (distance g x y).getD 0 ≤
      (distance g (twoSweeps g s).1 (twoSweeps g s).2).getD 0 := by
  intro x y
  let a := sweep g s
  let b := sweep g a
  have h1 (u : Fin n) : treeDistance (address s) (address u) ≤
      treeDistance (address s) (address a) := by
    obtain ⟨k,bound,out⟩ := sweep_spec g s u _ (metric s u)
    rw [metric,Option.some.injEq] at out
    rw [← out] at bound
    exact bound
  have h2 (u : Fin n) : treeDistance (address a) (address u) ≤
      treeDistance (address a) (address b) := by
    obtain ⟨k,bound,out⟩ := sweep_spec g a u _ (metric a u)
    rw [metric,Option.some.injEq] at out
    rw [← out] at bound
    exact bound
  have h := fourPoint (address s) (address a) (address x) (address y)
  simp only [twoSweeps,metric,Option.getD_some]
  change treeDistance (address x) (address y) ≤ treeDistance (address a) (address b)
  have hx := h1 x
  have hy := h1 y
  have ax := h2 x
  have ay := h2 y
  omega

end CLRS.GraphAlgorithms.BFS.Diameter
