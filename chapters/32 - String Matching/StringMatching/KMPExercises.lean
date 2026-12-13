import StringMatching.KMPMatch
import Mathlib.Data.List.Rotate

namespace CLRS.StringMatching.KMP

variable {α : Type} [DecidableEq α]

/-- Search one copy against the concatenation of two copies of the other word. -/
def cyclicRotation (p t : List α) : Bool :=
  if p.length = t.length then !(search p (t++t)).1.isEmpty else false

private theorem window_double (t : List α) (k : ℕ) (b : k ≤ t.length) :
    ((t++t).drop k).take t.length = t.rotate k := by
  rw [List.drop_append_of_le_length b,List.rotate_eq_drop_append_take b]
  have e : t.length = (t.drop k).length+k := by simp; omega
  rw [e,List.take_append]

theorem cyclicRotation_correct (p t : List α) :
    cyclicRotation p t = true ↔ ∃ k, t.rotate k = p := by
  constructor
  · intro hm
    by_cases h : p.length=t.length
    · have hne : (search p (t++t)).1 ≠ [] := by simpa [cyclicRotation,h] using hm
      obtain ⟨k,km⟩ := List.exists_mem_of_ne_nil _ hne
      have matchK := (search_correct _ _ _).mp km
      have fits := matchK.fits
      simp only [List.length_append,h] at fits
      have b : k ≤ t.length := by omega
      have eq := matchK.2
      rw [h,window_double _ _ b] at eq
      exact ⟨k,eq⟩
    · simp [cyclicRotation,h] at hm
  · rintro ⟨k,rfl⟩
    cases t with
    | nil => simp [cyclicRotation,search]
    | cons x xs =>
      let t := x::xs
      change cyclicRotation (t.rotate k) t = true
      rw [← List.rotate_mod t k]
      have b : k%t.length ≤ t.length := Nat.le_of_lt (Nat.mod_lt _ (by simp [t]))
      rw [cyclicRotation,if_pos (List.length_rotate _ _)]
      have hm : MatchAt (t.rotate (k%t.length)) (t++t) (k%t.length) :=
        ⟨by simp; omega,by rw [List.length_rotate,window_double _ _ b]⟩
      have mem := (search_correct _ _ _).mpr hm
      cases hl : (search (t.rotate (k%t.length)) (t++t)).1 with
      | nil => simp [hl] at mem
      | cons x xs => rfl

theorem rotation_comparisons (p t : List α) (h : p.length=t.length) :
    (search p (t++t)).2 ≤ 6*t.length := by
  have b := search_cost p (t++t)
  simp only [h,List.length_append] at b
  omega

/-- All prefix lengths visited by repeatedly following a failure link, including
the supplied starting length and the final zero. -/
def links (f : ℕ → ℕ) (q : ℕ) : List ℕ :=
  if h : f q < q then q :: links f (f q) else [q]
termination_by q

theorem links_length (f : ℕ → ℕ) (q : ℕ) : (links f q).length ≤ q+1 := by
  rw [links]
  split
  · have b := links_length f (f q)
    simp only [List.length_cons]
    omega
  · simp
termination_by q
decreasing_by assumption

theorem links_spec (p : List α) (f : ℕ → ℕ) (q i : ℕ) (bound : q ≤ p.length)
    (ok : TableOK p f q) : i ∈ links f q ↔ i ≤ q ∧ p.take i <:+ p.take q := by
  rw [links]
  by_cases qz : q = 0
  · subst q
    simp only [Nat.not_lt_zero, dite_false,List.mem_singleton,Nat.le_zero]
    exact ⟨fun h => h ▸ ⟨rfl,⟨[],by simp⟩⟩,And.left⟩
  · have border := ok q (by omega) le_rfl
    have below : f q < q := by have := border.bound; omega
    rw [dif_pos below,List.mem_cons]
    have rec := links_spec p f (f q) i (by omega) (fun j jp jb => ok j jp (by omega))
    rw [rec]
    constructor
    · rintro (rfl | ⟨hb,hs⟩)
      · exact ⟨le_rfl,⟨[],by simp⟩⟩
      · exact ⟨by omega,hs.trans border.suffix⟩
    · rintro ⟨hb,hs⟩
      by_cases eq : i = q
      · exact Or.inl eq
      · have b := border.greatest i (by omega) hs
        exact Or.inr ⟨b,List.suffix_of_suffix_length_le hs border.suffix (by simp; omega)⟩
termination_by q
decreasing_by omega

theorem prefix_concatenation (p t : List α) (s : ℕ) (hp : 0 < p.length) :
    MatchAt p t s ↔ s+p.length ≤ t.length ∧
      p.length ∈ links (read (prefixTable (p++t))) (p.length+(s+p.length)) := by
  rw [show (MatchAt p t s) = (s+p.length ≤ t.length ∧ p <:+ t.take (s+p.length)) by
    apply propext
    constructor
    · intro hm
      obtain ⟨l,r,hl,eq⟩ := matchAt_append_iff.mp hm
      refine ⟨hm.fits,⟨l,?_⟩⟩
      rw [eq,← hl,← List.length_append,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
    · rintro ⟨bound,c,h⟩
      have leq := congrArg List.length h
      rw [List.length_append,List.length_take_of_le bound] at leq
      refine matchAt_append_iff.mpr ⟨c,t.drop (s+p.length),by omega,?_⟩
      rw [h,List.take_append_drop]]
  apply and_congr_right
  intro b
  let q := p.length + (s+p.length)
  have qt : q ≤ (p++t).length := by simp [q]; omega
  rw [links_spec (p++t) _ q p.length qt (fun i ip il => prefixTable_correct _ i ip (il.trans qt))]
  simp only [q, Nat.le_add_right, true_and, List.take_append, Nat.sub_eq_iff_eq_add,
    List.take_length, Nat.add_sub_cancel_left]
  rw [List.take_append_of_le_length (Nat.le_refl p.length),List.take_length]
  constructor
  · intro h
    exact h.trans (List.suffix_append _ _)
  · intro h
    obtain ⟨c,hc⟩ := h
    have l := congrArg List.length hc
    simp only [List.length_append,List.length_take,List.length_take_of_le b] at l
    have cp : p.length ≤ c.length := by omega
    have eq := congrArg (List.drop p.length) hc
    have dr : (p ++ t.take (s+p.length)).drop p.length = t.take (s+p.length) := by
      simpa using List.drop_append (l₁:=p) (l₂:=t.take (s+p.length)) 0
    rw [List.drop_append_of_le_length cp,dr] at eq
    exact ⟨c.drop p.length,eq⟩

theorem constant_border (a : α) (m q : ℕ) (qp : 0 < q) (qb : q ≤ m) :
    read (prefixTable (List.replicate m a)) q = q-1 := by
  have b := prefixTable_correct (List.replicate m a) q qp (by simpa using qb)
  refine le_antisymm b.bound (b.greatest (q-1) le_rfl ?_)
  rw [List.take_replicate,List.take_replicate,Nat.min_eq_left (by omega : q-1 ≤ m),
    Nat.min_eq_left qb]
  refine ⟨List.replicate 1 a,?_⟩
  rw [List.replicate_append_replicate,show 1+(q-1)=q by omega]

theorem constant_links_length (a : α) (m q : ℕ) (qb : q ≤ m) :
    (links (read (prefixTable (List.replicate m a))) q).length = q+1 := by
  induction q with
  | zero => rw [links]; simp
  | succ q ih =>
    rw [links]
    have eq := constant_border a m (q+1) (by omega) qb
    rw [eq]
    simp only [Nat.add_sub_cancel,Nat.lt_succ_self,dif_pos,List.length_cons]
    rw [ih (by omega)]

theorem advance_cost_pos (get : ℕ → Option α) (f : ℕ → ℕ) (q : ℕ) (x : α) :
    1 ≤ (advance get f q x).2 := by
  rw [advance]
  split
  · exact le_rfl
  · split
    · simp
    · exact le_rfl

theorem scan_cost_lower (get : ℕ → Option α) (f : ℕ → ℕ) (m i q : ℕ) (t : List α) :
    t.length ≤ (scan get f m i q t).2 := by
  induction t generalizing i q with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    let step := advance get f q x
    have tail := ih (i+1) (reset m f step.1)
    have c := advance_cost_pos get f q x
    rw [scan]
    change xs.length+1 ≤ step.2 + (scan get f m (i+1) (reset m f step.1) xs).2
    exact (Nat.add_le_add tail c).trans (by rw [Nat.add_comm])

theorem search_cost_lower (p t : List α) (h : p ≠ []) :
    t.length ≤ (search p t).2 := by
  have h' : p.isEmpty = false := by cases p <;> simp_all
  rw [search]
  simp only [h',Bool.false_eq_true,if_false,Prod.snd]
  exact (scan_cost_lower _ _ _ _ _ _).trans (Nat.le_add_left _ _)

/-- info: [0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 3, 4, 5, 6, 7, 8] -/
#guard_msgs in
#eval (prefixTable "ababbabbabbababbabb".toList).toList.drop 1

end CLRS.StringMatching.KMP
