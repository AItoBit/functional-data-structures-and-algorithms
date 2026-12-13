import ShortestPaths.Arbitrage

namespace CLRS.ShortestPaths.Arbitrage

/-- All currencies are available as terminal currencies. A complete row is
materialized once and then reused by every indexed lookup in the next row. -/
def allTable (r : Fin n → Fin n → ℚ) : ℕ → Vector (Option (Candidate n)) n
  | 0 => Vector.ofFn fun _ => some (1,[])
  | k+1 =>
    let prev := allTable r k
    Vector.ofFn fun u =>
      choose (some (1,[]) :: (List.finRange n).map fun v =>
        (prev.get v).map fun (p,vs) => (r u v*p,v::vs))

theorem allTable_sound (r : Fin n → Fin n → ℚ) (k : ℕ) (u : Fin n)
    (out : Candidate n) (h : (allTable r k).get u = some out) :
    ∃ v, Walk r u v out.2 out.1 := by
  induction k generalizing u out with
  | zero =>
    simp [allTable] at h
    cases h
    exact ⟨_,.nil _⟩
  | succ k ih =>
    simp only [allTable,vector_ofFn_get] at h
    rcases List.mem_cons.mp (choose_value h) with hInit | other
    · have eq := Option.some.inj hInit
      cases eq
      exact ⟨_,.nil _⟩
    · obtain ⟨v,_,eq⟩ := List.mem_map.mp other
      cases ev : (allTable r k).get v with
      | none => simp [ev] at eq
      | some p =>
        rw [ev] at eq
        change some (r u v*p.1,v::p.2) = some out at eq
        have eq := Option.some.inj eq
        subst out
        obtain ⟨t,walk⟩ := ih v p ev
        exact ⟨t,.cons walk⟩

theorem allTable_complete (r : Fin n → Fin n → ℚ) (positive : ∀ u v, 0 < r u v)
    {t u : Fin n} {vs : List (Fin n)} {p : ℚ} (w : Walk r u t vs p)
    (k : ℕ) (h : vs.length ≤ k) : Upper ((allTable r k).get u) p := by
  induction w generalizing k with
  | nil u =>
    cases k with
    | zero => simp [allTable,Upper]
    | succ k =>
      simp only [allTable,vector_ofFn_get,choose_upper]
      refine ⟨some (1,[]),?_,?_⟩ <;> simp [Upper]
  | @cons u z v vs p tail ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have len : vs.length ≤ k := by simp at h; omega
      obtain ⟨⟨q,qs⟩,e,ub⟩ := ih k len
      simp only [allTable,vector_ofFn_get,choose_upper]
      refine ⟨some (r u z*q,z::qs),?_,?_⟩
      · apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨z,List.mem_finRange z,by simp [e]⟩
      · exact ⟨_,rfl,mul_le_mul_of_nonneg_left ub (positive _ _).le⟩

def score (r : Fin n → Fin n → ℚ) (u : Fin n) : ℚ :=
  (((allTable r n).get u).map Prod.fst).getD 1

theorem score_bound (r : Fin n → Fin n → ℚ) {v : Fin n} {p : ℚ}
    (h : Upper ((allTable r n).get v) p) : p ≤ score r v := by
  obtain ⟨p,h,le⟩ := h
  simpa [score,h] using le

theorem score_witness (r : Fin n → Fin n → ℚ) (rates : ∀ u v, 0 < r u v) (u : Fin n) :
    ∃ v vs, Walk r u v vs (score r u) := by
  have up := allTable_complete r rates (Walk.nil (r:=r) u) n (Nat.zero_le _)
  obtain ⟨out,h,le⟩ := up
  obtain ⟨v,hv⟩ := allTable_sound r n u out h
  exact ⟨v,out.2,by simpa [score,h] using hv⟩

/-- Perform the extra Bellman–Ford edge scan using exact rational products.
The candidate comparisons number at most (n^3+n^2). -/
def detect (r : Fin n → Fin n → ℚ) : Bool :=
  let row := allTable r n
  let d := fun v => ((row.get v).map Prod.fst).getD 1
  (List.finRange n).any fun u => (List.finRange n).any fun v => decide (d u < r u v * d v)

theorem detect_exact (r : Fin n → Fin n → ℚ) (rates : ∀ u v, 0 < r u v) :
    detect r = true ↔ ∃ v vs q, Walk r v v vs q ∧ 1 < q := by
  have compare : detect r = true ↔ ∃ u v, score r u < r u v * score r v := by
    simp [detect,score,List.any_eq_true]
  rw [compare]
  constructor
  · intro ⟨u,v,bad⟩
    by_contra! h
    obtain ⟨t,vs,w⟩ := score_witness r rates v
    obtain ⟨ts,k,p,nd,hk⟩ := (Walk.cons (u:=u) w).shorten rates
      (fun a as x walk _ => h a as x walk)
    have bound : ts.length ≤ n := by
      have ub := Finset.card_le_univ (u::ts).toFinset
      rw [List.toFinset_card_of_nodup nd] at ub
      simp at ub
      omega
    exact (not_lt_of_ge (hk.trans (score_bound r (allTable_complete r rates p n bound)))) bad
  · intro ⟨v,vs,q,w,profit⟩
    by_contra! h
    have chain {a b : Fin n} {as : List (Fin n)} {z : ℚ} (p : Walk r a b as z) :
        z * score r b ≤ score r a := by
      induction p with
      | nil => simp
      | @cons a m b ms z rest ih =>
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (rates _ _).le).trans (h a m)
    have lp : 0 < score r v := by
      have up := allTable_complete r rates (Walk.nil (r:=r) v) n (Nat.zero_le _)
      exact (by decide : (0 : ℚ) < 1).trans_le (score_bound r up)
    have lb := mul_lt_mul_of_pos_right profit lp
    rw [one_mul] at lb
    exact (not_lt_of_ge (chain w)) lb

def detectionBudget (n : ℕ) := n*n*n+n*n

end CLRS.ShortestPaths.Arbitrage
