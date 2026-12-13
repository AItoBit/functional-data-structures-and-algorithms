import Quick.Hoare

namespace CLRS.Quick.Hoare

variable {α : Type*} [LinearOrder α]

/-- The subarrays in the recursion are inclusive at both ends. -/
def sort (A : ℕ → α) (p r : ℕ) : ℕ → α :=
  if h : p < r then
    let out := partition A p r
    have hs := partition_spec A h
    let B := sort out.2 p out.1
    sort B (out.1+1) r
  else A
termination_by r-p
decreasing_by all_goals have := hs.1; have := hs.2.1; omega

def trace (A : ℕ → α) (x : α) (p r i j : ℕ) : List (ℕ × ℕ × (ℕ → α)) :=
  let u := left A x i r
  let v := right A x p j
  if h : u < v ∧ i ≤ u ∧ v ≤ j then
    let B := swap A u v
    (u,v,B) :: trace B x p r (u+1) (v-1)
  else [(u,v,A)]
termination_by j
decreasing_by omega

theorem trace_result (A : ℕ → α) (x : α) (p r i j : ℕ) :
    (trace A x p r i j).getLast?.map (fun (_,v,B) => (v,B)) = some (run A x p r i j) := by
  rw [trace,run]
  split
  · next h =>
    let B := swap A (left A x i r) (right A x p j)
    have ih := trace_result B x p r (left A x i r + 1) (right A x p j - 1)
    cases e : trace B x p r (left A x i r + 1) (right A x p j - 1) with
    | nil => simp [e] at ih
    | cons hd tl => simpa [B,e] using ih
  · simp
termination_by j
decreasing_by omega

def exampleArray (k : ℕ) : ℕ := [13,19,9,5,12,8,7,4,11,2,6,21][k]?.getD 0

def exampleTrace : List (ℕ × ℕ × List ℕ) :=
  (trace exampleArray 13 0 11 0 11).map (fun (u,v,B) =>
    (u+1,v+1,(List.range 12).map B))

def exampleRoundOne := swap exampleArray 0 10
def exampleRoundTwo := swap exampleRoundOne 1 9

private theorem left_example₁ : left exampleArray 13 0 11 = 0 := by
  rw [left,if_neg (by decide)]

private theorem right_example₁ : right exampleArray 13 0 11 = 10 := by
  rw [right,if_pos (by decide)]
  change right exampleArray 13 0 10 = 10
  rw [right,if_neg (by decide)]

private theorem left_example₂ : left exampleRoundOne 13 1 11 = 1 := by
  rw [left,if_neg (by decide)]

private theorem right_example₂ : right exampleRoundOne 13 0 9 = 9 := by
  rw [right,if_neg (by decide)]

private theorem left_example₃ : left exampleRoundTwo 13 2 11 = 9 := by
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 3 11 = 9
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 4 11 = 9
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 5 11 = 9
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 6 11 = 9
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 7 11 = 9
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 8 11 = 9
  rw [left,if_pos (by decide)]
  change left exampleRoundTwo 13 9 11 = 9
  rw [left,if_neg (by decide)]

private theorem right_example₃ : right exampleRoundTwo 13 0 8 = 8 := by
  rw [right,if_neg (by decide)]

/-- The scan indices are reported in the chapter's one-based convention. -/
theorem worked_example : exampleTrace =
    [(1,11,[6,19,9,5,12,8,7,4,11,2,13,21]),
     (2,10,[6,2,9,5,12,8,7,4,11,19,13,21]),
     (10,9,[6,2,9,5,12,8,7,4,11,19,13,21])] := by
  unfold exampleTrace
  rw [trace,left_example₁,right_example₁,dif_pos (by decide)]
  change ([(0,10,exampleRoundOne)] ++ trace exampleRoundOne 13 0 11 1 9).map _ = _
  rw [trace,left_example₂,right_example₂,dif_pos (by decide)]
  change ([(0,10,exampleRoundOne),(1,9,exampleRoundTwo)] ++ trace exampleRoundTwo 13 0 11 2 8).map _ = _
  rw [trace,left_example₃,right_example₃,dif_neg (by decide)]
  decide +kernel


omit [LinearOrder α] in
theorem stays {e : Equiv.Perm ℕ} {a b k : ℕ}
    (h : ∀ j, j < a ∨ b < j → e j = j) (hk : a ≤ k) (hb : k ≤ b) :
    a ≤ e k ∧ e k ≤ b := by
  by_cases z : e k < a ∨ b < e k
  · have eq := e.injective (h (e k) z)
    omega
  · omega

omit [LinearOrder α] in
theorem perm_widen {a b p r : ℕ} {A B : ℕ → α} (h : Permutes a b A B)
    (hp : p ≤ a) (hr : b ≤ r) : Permutes p r A B := by
  obtain ⟨e,he,hf⟩ := h
  exact ⟨e,he,fun j hj => hf j (by omega)⟩

theorem sort_spec (A : ℕ → α) (p r : ℕ) :
    Permutes p r A (sort A p r) ∧
      ∀ i j, p ≤ i → i ≤ j → j ≤ r → sort A p r i ≤ sort A p r j := by
  rw [sort]
  split
  · rename_i h
    let out := partition A p r
    have hs := partition_spec A h
    change p ≤ out.1 ∧ out.1 < r ∧ Permutes p r A out.2 ∧
      (∀ i j, p ≤ i → i ≤ out.1 → out.1 < j → j ≤ r → out.2 i ≤ out.2 j) at hs
    obtain ⟨hp,hr,h0,hcross⟩ := hs
    let B := sort out.2 p out.1
    let C := sort B (out.1+1) r
    change Permutes p r A C ∧ _
    have h₁ := sort_spec out.2 p out.1
    have h₂ := sort_spec B (out.1+1) r
    refine ⟨h0.trans ((perm_widen h₁.1 le_rfl hr.le).trans (perm_widen h₂.1 (by omega) le_rfl)),?_⟩
    obtain ⟨e,he,ef⟩ := h₁.1
    obtain ⟨d,hd,df⟩ := h₂.1
    intro i j hi hij hj
    change C i ≤ C j
    change ∀ k, C k = B (d k) at hd
    change ∀ k, B k = out.2 (e k) at he
    by_cases q : j ≤ out.1
    · rw [hd,hd,df i (Or.inl (by omega)),df j (Or.inl (by omega))]
      exact h₁.2 i j hi hij q
    · by_cases s : i ≤ out.1
      · rw [hd,hd,df i (Or.inl (by omega)),he,he,ef (d j) (Or.inr (by
          have a := (stays df (show out.1+1 ≤ j by omega) hj).1
          omega))]
        obtain ⟨a,b⟩ := stays ef hi s
        obtain ⟨c,d⟩ := stays df (show out.1+1 ≤ j by omega) hj
        exact hcross _ _ a b (by omega) d
      · exact h₂.2 i j (by omega) hij hj
  · rename_i h
    refine ⟨⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro i j a b c
    have e : i = j := by omega
    rw [e]
termination_by r-p
decreasing_by all_goals omega

end CLRS.Quick.Hoare
