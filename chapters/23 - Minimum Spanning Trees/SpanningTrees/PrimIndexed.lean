import SpanningTrees.PrimMatrix

/-! Indexed visited flags for the matrix implementation. The full vertex
scan uses direct bit reads and tentative-key reads. The proof compares
the result and accounting to the abstract finite-set implementation. -/
namespace CLRS.SpanningTrees.PrimMatrix

variable {E : Type*} [DecidableEq E] {n : ℕ}

def BitsMatch (seen : Finset (Fin n)) (bits : Vector Bool n) : Prop :=
  ∀ x : Fin n, bits[x.val] = decide (x ∈ seen)

def leastOnBits (w : E → ℤ) (bits : Vector Bool n) (keys : Keys n E) :
    List (Fin n) → Option E
  | [] => none
  | v::vs => if bits[v.val] then leastOnBits w bits keys vs
    else better w (keys[v.val]) (leastOnBits w bits keys vs)

omit [DecidableEq E] in
theorem leastOnBits_eq (w : E → ℤ) (seen : Finset (Fin n)) (keys : Keys n E)
    (bits : Vector Bool n) (matchBits : BitsMatch seen bits) (vs : List (Fin n)) :
    leastOnBits w bits keys vs = leastOn w seen keys vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [leastOnBits,leastOn,matchBits v,ih]
    simp

theorem set_bitsMatch (seen : Finset (Fin n)) (bits : Vector Bool n) (v : Fin n)
    (m : BitsMatch seen bits) : BitsMatch (insert v seen) (bits.set v.val true) := by
  intro x
  by_cases h : v = x
  · subst x
    simp
  · have ne : v.val ≠ x.val := fun e => h (Fin.ext e)
    rw [Vector.getElem_set_ne _ _ ne,m x]
    simp [Finset.mem_insert,Ne.symm h]

def startBits (root : Fin n) : Vector Bool n :=
  (Vector.replicate n false).set root.val true

theorem start_bitsMatch (root : Fin n) : BitsMatch {root} (startBits root) := by
  simpa only [startBits,Finset.insert_empty] using set_bitsMatch ∅ (Vector.replicate n false) root (by
    intro x; simp)

private theorem shrink (seen : Finset (Fin n)) (v : Fin n) (h : v ∉ seen) :
    (Finset.univ \ insert v seen).card < (Finset.univ \ seen).card := by
  apply Finset.card_lt_card
  have eq : Finset.univ \ insert v seen = (Finset.univ \ seen).erase v := by
    ext x
    simp [Finset.mem_insert,and_comm]
  rw [eq]
  exact Finset.erase_ssubset (by simp [h])

def runIndexed (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (seen : Finset (Fin n)) (bits : Vector Bool n) (keys : Keys n E)
    (chosen : Finset E) : Finset E × ℕ :=
  match leastOnBits w bits keys (List.finRange n) with
  | none => (chosen,n)
  | some e =>
    let v := outside ends seen e
    if hv : v ∈ seen then (chosen,n)
    else
      let out := runIndexed ends matrix w (insert v seen) (bits.set v.val true)
        (relax matrix w keys v) (insert e chosen)
      (out.1, out.2 + (2*n+1))
termination_by (Finset.univ \ seen).card
decreasing_by exact shrink _ _ hv

theorem runIndexed_eq (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (seen : Finset (Fin n)) (bits : Vector Bool n) (keys : Keys n E) (chosen : Finset E)
    (m : BitsMatch seen bits) :
    runIndexed ends matrix w seen bits keys chosen = run ends matrix w seen keys chosen := by
  rw [runIndexed.eq_def,run.eq_def,leastOnBits_eq w seen keys bits m]
  change (match least w seen keys with
  | none => (chosen,n)
  | some e =>
    let v := outside ends seen e
    if hv : v ∈ seen then (chosen,n)
    else
      let out := runIndexed ends matrix w (insert v seen) (bits.set v.val true)
        (relax matrix w keys v) (insert e chosen)
      (out.1, out.2 + (2*n+1))) = _
  cases he : least w seen keys with
  | none => rfl
  | some e =>
    dsimp only
    by_cases h : outside ends seen e ∈ seen
    · simp [h]
    · simp only [dif_neg h]
      rw [runIndexed_eq ends matrix w _ _ _ _ (set_bitsMatch seen bits _ m)]
termination_by (Finset.univ \ seen).card
decreasing_by exact shrink _ _ (by assumption)

def primIndexed (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (root : Fin n) : Finset E × ℕ :=
  runIndexed ends matrix w {root} (startBits root) (firstRow matrix root) ∅

theorem primIndexed_correct (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (G : Finset E) (root : Fin n) (hm : MatrixValid ends w G matrix)
    (connected : Connected ends G) :
    Optimal ends w G (primIndexed ends matrix w root).1 ∧
      (primIndexed ends matrix w root).2 ≤ n + n*(2*n+1) := by
  unfold primIndexed
  rw [runIndexed_eq ends matrix w _ _ _ _ (start_bitsMatch root)]
  exact prim_correct ends matrix w G root hm connected

end CLRS.SpanningTrees.PrimMatrix
