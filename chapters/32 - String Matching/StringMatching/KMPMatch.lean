import StringMatching.KMPTable
import StringMatching.Core

namespace CLRS.StringMatching.KMP

variable {α : Type} [DecidableEq α]

def reset (m : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ := if r = m then f r else r

theorem reset_best (p t : List α) (f : ℕ → ℕ) (r : ℕ) (nonempty : 0 < p.length)
    (ok : TableOK p f p.length) (best : Best p t p.length r) :
    Best p t (p.length-1) (reset p.length f r) := by
  unfold reset
  split
  · rename_i h
    subst r
    have border := ok p.length nonempty le_rfl
    refine ⟨border.bound,border.suffix.trans best.suffix,?_⟩
    intro i ib suf
    apply border.greatest i ib
    exact List.suffix_of_suffix_length_le suf best.suffix (by simpa using Nat.min_le_right i p.length)
  · have bound := best.bound
    exact ⟨by omega,best.suffix,fun i b h => best.greatest i (by omega) h⟩

theorem best_accept (p t : List α) (r : ℕ) (best : Best p t p.length r) :
    r = p.length ↔ p <:+ t := by
  constructor
  · rintro rfl
    simpa using best.suffix
  · intro h
    have h' := best.greatest p.length le_rfl (by simpa using h)
    exact le_antisymm best.bound h'

/-- The scan reports exclusive end positions. On an accepting transition, it
immediately follows the full pattern's failure link before the next symbol. -/
def scan (get : ℕ → Option α) (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → List α → List ℕ × ℕ
  | _,_,[] => ([],0)
  | i,q,x::xs =>
    let step := advance get f q x
    let tail := scan get f m (i+1) (reset m f step.1) xs
    (if step.1 = m then (i+1)::tail.1 else tail.1,step.2+tail.2)

theorem scan_ends (p : List α) (get : ℕ → Option α) (f : ℕ → ℕ)
    (same : ∀ i, get i = p[i]?) (nonempty : 0 < p.length) (ok : TableOK p f p.length)
    (text remaining : List α) (q e : ℕ) (best : Best p text (p.length-1) q) :
    e ∈ (scan get f p.length text.length q remaining).1 ↔
      ∃ j, 0 < j ∧ j ≤ remaining.length ∧ e = text.length+j ∧ p <:+ text++remaining.take j := by
  induction remaining generalizing text q with
  | nil => simp [scan]
  | cons x xs ih =>
    let step := advance get f q x
    have after : Best p (text++[x]) p.length step.1 := by
      simpa [show p.length-1+1=p.length by omega] using
        advance_best p text get f (p.length-1) q x same (by omega)
          (fun i ip il => ok i ip (by omega)) best
    have rest := ih (text++[x]) (reset p.length f step.1) (reset_best _ _ _ _ nonempty ok after)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] at rest
    have acc := best_accept _ _ _ after
    rw [scan]
    change e ∈ (if step.1=p.length then (text.length+1)::
      (scan get f p.length (text.length+1) (reset p.length f step.1) xs).1 else
      (scan get f p.length (text.length+1) (reset p.length f step.1) xs).1) ↔ _
    have rest_forward (h : e ∈ (scan get f p.length (text.length+1) (reset p.length f step.1) xs).1) :
        ∃ j, 0 < j ∧ j ≤ (x::xs).length ∧ e = text.length+j ∧ p <:+ text++(x::xs).take j := by
      obtain ⟨j,jp,jb,eq,suf⟩ := rest.mp h
      exact ⟨j+1,by omega,by simpa,by omega,by simpa [List.append_assoc] using suf⟩
    constructor
    · intro h
      split at h
      · rename_i yes
        rcases List.mem_cons.mp h with eq | tail
        · exact ⟨1,by omega,by simp,eq,by simpa using acc.mp yes⟩
        · exact rest_forward tail
      · exact rest_forward h
    · rintro ⟨j,jp,jb,eq,suf⟩
      cases j with
      | zero => omega
      | succ j =>
        by_cases jz : j=0
        · subst j
          have b : step.1=p.length := acc.mpr (by simpa using suf)
          simp [b,eq]
        · have b : e ∈ (scan get f p.length (text.length+1) (reset p.length f step.1) xs).1 :=
            rest.mpr ⟨j,by omega,by simpa using jb,by omega,by simpa [List.append_assoc] using suf⟩
          split
          · exact List.mem_cons_of_mem _ b
          · exact b

theorem scan_cost (p : List α) (get : ℕ → Option α) (f : ℕ → ℕ)
    (same : ∀ i, get i = p[i]?) (nonempty : 0 < p.length) (ok : TableOK p f p.length)
    (text remaining : List α) (q : ℕ) (best : Best p text (p.length-1) q) :
    (scan get f p.length text.length q remaining).2 ≤ q+2*remaining.length := by
  induction remaining generalizing text q with
  | nil => simp [scan]
  | cons x xs ih =>
    let step := advance get f q x
    have after : Best p (text++[x]) p.length step.1 := by
      simpa [show p.length-1+1=p.length by omega] using
        advance_best p text get f (p.length-1) q x same (by omega)
          (fun i ip il => ok i ip (by omega)) best
    have rest := ih (text++[x]) (reset p.length f step.1) (reset_best _ _ _ _ nonempty ok after)
    have cost : step.2 + step.1 ≤ q+2 := advance_cost _ _ _ _
    have smaller : reset p.length f step.1 ≤ step.1 := by
      unfold reset
      split
      · rename_i e
        rw [e]
        exact (ok _ nonempty le_rfl).bound.trans (Nat.sub_le _ _)
      · exact le_rfl
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] at rest
    rw [scan]
    change step.2 + (scan get f p.length (text.length+1) (reset p.length f step.1) xs).2 ≤ _
    simp only [List.length_cons]
    omega

private theorem initial_best (p : List α) (hp : 0 < p.length) : Best p [] (p.length-1) 0 := by
  refine ⟨Nat.zero_le _,List.nil_suffix,?_⟩
  intro i ib h
  have b := h.length_le
  rw [List.length_take_of_le (ib.trans (Nat.sub_le _ _))] at b
  exact b

def search (p t : List α) : List ℕ × ℕ :=
  if p.isEmpty then (List.range (t.length+1),0) else
  let a := p.toArray
  let get := fun i => a[i]?
  let tab := prepare get p.length
  let found := scan get (read tab.1) p.length 0 0 t
  (found.1.map (· - p.length), tab.2+found.2)

private theorem match_suffix_iff (p t : List α) (s : ℕ) :
    MatchAt p t s ↔ s+p.length ≤ t.length ∧ p <:+ t.take (s+p.length) := by
  constructor
  · intro hm
    obtain ⟨l,r,hl,eq⟩ := (matchAt_append_iff.mp hm)
    refine ⟨hm.fits,⟨l,?_⟩⟩
    rw [eq,← hl,← List.length_append,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  · rintro ⟨bound,c,h⟩
    have leq := congrArg List.length h
    rw [List.length_append,List.length_take_of_le bound] at leq
    refine matchAt_append_iff.mpr ⟨c,t.drop (s+p.length),by omega,?_⟩
    rw [h,List.take_append_drop]

theorem search_correct (p t : List α) (s : ℕ) :
    s ∈ (search p t).1 ↔ MatchAt p t s := by
  rw [search]
  by_cases ep : p = []
  · subst p
    simp [matchAt_empty]
    omega
  · have nonempty : 0 < p.length := by cases p <;> simp_all
    have hp : p.isEmpty = false := by cases p <;> simp_all
    simp only [hp,Bool.false_eq_true,if_false,Prod.fst,List.mem_map]
    let get : ℕ → Option α := fun i => p.toArray[i]?
    let f := read (prepare get p.length).1
    have same : ∀ i, get i = p[i]? := fun _ => List.getElem?_toArray
    have h := scan_ends p get f same nonempty
      (prepare_correct p get same p.length le_rfl) [] t 0
    simp only [List.length_nil,Nat.zero_add,List.nil_append] at h
    change (∃ e, e ∈ (scan get f p.length 0 0 t).1 ∧ e-p.length=s) ↔ _
    rw [match_suffix_iff]
    constructor
    · rintro ⟨e,em,es⟩
      obtain ⟨j,jp,jb,he,js⟩ := h e (initial_best p nonempty) |>.mp em
      subst e
      have m := js.length_le
      rw [List.length_take_of_le jb] at m
      have eq : s+p.length = j := by omega
      exact ⟨eq.symm ▸ jb,eq.symm ▸ js⟩
    · rintro ⟨bound,suf⟩
      exact ⟨s+p.length,(h _ (initial_best p nonempty)).mpr
        ⟨s+p.length,by omega,bound,rfl,suf⟩,by omega⟩

theorem search_cost (p t : List α) :
    (search p t).2 ≤ 2*(p.length-1) + 2*t.length := by
  rw [search]
  split
  · simp
  · rename_i hp
    have nonempty : 0 < p.length := by
      cases p <;> simp_all
    let get := fun i : ℕ => p.toArray[i]?
    have same : ∀ i, get i = p[i]? := fun _ => List.getElem?_toArray
    have prep := prepare_cost p get same p.length le_rfl
    have scans := scan_cost p get (read (prepare get p.length).1) same nonempty
      (prepare_correct p get same p.length le_rfl) [] t 0 (initial_best p nonempty)
    change (prepare get p.length).2 +
      (scan get (read (prepare get p.length).1) p.length 0 0 t).2 ≤ _
    simp only [List.length_nil,Nat.zero_add,Nat.add_zero] at scans
    omega

end CLRS.StringMatching.KMP
