import SpanningTrees.Prim
import Mathlib.Data.Fintype.Card
import Init.Data.Vector.Lemmas

/-! Quadratic Prim using an adjacency matrix (Exercise 23.2-2).
Each of the n tentative vertex keys stores its current best incoming
edge. Extracting a minimum scans the n keys; visiting a fresh vertex
relaxes its n-entry matrix row. -/

namespace CLRS.SpanningTrees.PrimMatrix

variable {E : Type*} [DecidableEq E] {n : ℕ}

abbrev Matrix (n : ℕ) (E : Type*) := Vector (Vector (Option E) n) n
abbrev Keys (n : ℕ) (E : Type*) := Vector (Option E) n

def entry (matrix : Matrix n E) (x y : Fin n) : Option E :=
  matrix[x.val][y.val]

def Best (w : E → ℤ) (p : E → Prop) : Option E → Prop
  | none => ∀ e, ¬p e
  | some e => p e ∧ ∀ f, p f → w e ≤ w f

def better (w : E → ℤ) : Option E → Option E → Option E
  | none,b => b
  | a,none => a
  | some a,some b => if w a ≤ w b then some a else some b

omit [DecidableEq E] in
theorem Best.congr {w : E → ℤ} {p q : E → Prop} {e : Option E}
    (h : Best w p e) (equ : ∀ a, p a ↔ q a) : Best w q e := by
  cases e with
  | none => exact fun a ha => h a ((equ a).mpr ha)
  | some a => exact ⟨(equ a).mp h.1,fun b hb => h.2 b ((equ b).mpr hb)⟩

omit [DecidableEq E] in
theorem better_best {w : E → ℤ} {p q : E → Prop} {a b : Option E}
    (ha : Best w p a) (hb : Best w q b) :
    Best w (fun e => p e ∨ q e) (better w a b) := by
  cases a with
  | none =>
    cases b <;> exact hb.congr (fun e => ⟨Or.inr, fun h => h.resolve_left (ha e)⟩)
  | some a =>
    cases b with
    | none =>
      exact ha.congr (fun e => ⟨Or.inl, fun h => h.resolve_right (hb e)⟩)
    | some b =>
      rw [better]
      split
      · exact ⟨Or.inl ha.1,fun f hf =>
          hf.elim (ha.2 f) (fun h => le_trans ‹w a ≤ w b› (hb.2 f h))⟩
      · exact ⟨Or.inr hb.1,fun f hf =>
          hf.elim (fun h => le_trans (le_of_not_ge ‹¬w a ≤ w b›) (ha.2 f h)) (hb.2 f)⟩

def MatrixValid (ends : E → Fin n × Fin n) (w : E → ℤ) (G : Finset E)
    (matrix : Matrix n E) : Prop :=
  ∀ x y, Best w (fun e => e ∈ G ∧ Joins ends e x y) (entry matrix x y)

def Into (ends : E → Fin n × Fin n) (G : Finset E) (seen : Finset (Fin n))
    (y : Fin n) (e : E) : Prop :=
  e ∈ G ∧ ∃ x ∈ seen, Joins ends e x y

def KeysValid (ends : E → Fin n × Fin n) (w : E → ℤ) (G : Finset E)
    (seen : Finset (Fin n)) (keys : Keys n E) : Prop :=
  ∀ y : Fin n, Best w (Into ends G seen y) (keys[y.val])

def firstRow (matrix : Matrix n E) (root : Fin n) : Keys n E := matrix[root.val]

omit [DecidableEq E] in
theorem firstRow_valid {ends : E → Fin n × Fin n} {w : E → ℤ} {G : Finset E}
    {matrix : Matrix n E} (h : MatrixValid ends w G matrix) (root : Fin n) :
    KeysValid ends w G {root} (firstRow matrix root) := by
  intro y
  exact (h root y).congr (by intro e; simp [Into])

def relax (matrix : Matrix n E) (w : E → ℤ) (keys : Keys n E)
    (vertex : Fin n) : Keys n E :=
  Vector.ofFn fun y : Fin n => better w (keys[y.val]) (entry matrix vertex y)

omit [DecidableEq E] in
theorem relax_valid {ends : E → Fin n × Fin n} {w : E → ℤ} {G : Finset E}
    {matrix : Matrix n E} {seen : Finset (Fin n)} {keys : Keys n E}
    (h : MatrixValid ends w G matrix) (k : KeysValid ends w G seen keys) (vertex : Fin n) :
    KeysValid ends w G (insert vertex seen) (relax matrix w keys vertex) := by
  intro y
  simpa only [relax,Vector.getElem_ofFn,Fin.eta] using
    (better_best (k y) (h vertex y)).congr (q := Into ends G (insert vertex seen) y) (by
      intro e
      constructor
      · rintro (⟨he,x,hx,j⟩|⟨he,j⟩)
        · exact ⟨he,x,Finset.mem_insert_of_mem hx,j⟩
        · exact ⟨he,vertex,Finset.mem_insert_self _ _,j⟩
      · rintro ⟨he,x,hx,j⟩
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact Or.inr ⟨he,j⟩
        · exact Or.inl ⟨he,x,hx,j⟩)

def leastOn (w : E → ℤ) (seen : Finset (Fin n)) (keys : Keys n E) :
    List (Fin n) → Option E
  | [] => none
  | v::vs => if v ∈ seen then leastOn w seen keys vs
    else better w (keys[v.val]) (leastOn w seen keys vs)

omit [DecidableEq E] in
theorem leastOn_best {ends : E → Fin n × Fin n} {w : E → ℤ} {G : Finset E}
    {seen : Finset (Fin n)} {keys : Keys n E}
    (k : KeysValid ends w G seen keys) (vs : List (Fin n)) :
    Best w (fun e => ∃ v ∈ vs, v ∉ seen ∧ Into ends G seen v e) (leastOn w seen keys vs) := by
  induction vs with
  | nil => simp [leastOn, Best]
  | cons v vs ih =>
    rw [leastOn]
    split <;> rename_i hm
    · exact ih.congr (by intro e; simp [hm])
    · exact (better_best (k v) ih).congr (by
        intro e
        constructor
        · rintro (hi|⟨x,hx,hs,hi⟩)
          · exact ⟨v,by simp,hm,hi⟩
          · exact ⟨x,List.mem_cons_of_mem _ hx,hs,hi⟩
        · rintro ⟨x,hx,hs,hi⟩
          rcases List.mem_cons.mp hx with rfl|hx
          · exact Or.inl hi
          · exact Or.inr ⟨x,hx,hs,hi⟩)

def least (w : E → ℤ) (seen : Finset (Fin n)) (keys : Keys n E) : Option E :=
  leastOn w seen keys (List.finRange n)

omit [DecidableEq E] in
theorem least_best {ends : E → Fin n × Fin n} {w : E → ℤ} {G : Finset E}
    {seen : Finset (Fin n)} {keys : Keys n E}
    (k : KeysValid ends w G seen keys) :
    Best w (fun e => e ∈ G ∧ Crosses ends (fun x => x ∈ seen) e) (least w seen keys) := by
  unfold least
  exact (leastOn_best k _).congr (by
    intro e
    constructor
    · rintro ⟨y,_,hy,he,x,hx,j⟩
      exact ⟨he,crosses_with j hx hy⟩
    · rintro ⟨he,⟨a,b⟩|⟨a,b⟩⟩
      · exact ⟨(ends e).2,by simp,b,he,(ends e).1,a,joins_ends ends e⟩
      · exact ⟨(ends e).1,by simp,a,he,(ends e).2,b,(joins_ends ends e).symm⟩)

private theorem add_fresh_decreasing (seen : Finset (Fin n)) {v : Fin n} (h : v ∉ seen) :
    (Finset.univ \ insert v seen).card < (Finset.univ \ seen).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hx ⊢
    exact hx.2
  · intro eq
    have hg : v ∈ Finset.univ \ seen := by simp [h]
    rw [← eq] at hg
    simp at hg

/-- Each call charges n key inspections. A successful visit charges n
row-cell inspections and one insertion into the selected edge set.
The counter measures the indexed-access model. -/
def run (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (seen : Finset (Fin n)) (keys : Keys n E) (chosen : Finset E) : Finset E × ℕ :=
  match least w seen keys with
  | none => (chosen,n)
  | some e =>
    let v := outside ends seen e
    if hv : v ∈ seen then (chosen,n)
    else
      let out := run ends matrix w (insert v seen) (relax matrix w keys v) (insert e chosen)
      (out.1, out.2 + (2*n+1))
termination_by (Finset.univ \ seen).card
decreasing_by exact add_fresh_decreasing _ (by assumption)

def prim (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (root : Fin n) : Finset E × ℕ :=
  run ends matrix w {root} (firstRow matrix root) ∅

theorem run_work (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (seen : Finset (Fin n)) (keys : Keys n E) (chosen : Finset E) :
    (run ends matrix w seen keys chosen).2 ≤ n + (Finset.univ \ seen).card * (2*n+1) := by
  rw [run.eq_def]
  split
  · simp
  · rename_i e he
    dsimp only
    split
    · simp
    · rename_i hv
      have ih := run_work ends matrix w (insert (outside ends seen e) seen)
        (relax matrix w keys (outside ends seen e)) (insert e chosen)
      have hd := add_fresh_decreasing seen hv
      have s := Nat.mul_le_mul_right (2*n+1) (show (Finset.univ \ insert (outside ends seen e) seen).card+1 ≤
        (Finset.univ \ seen).card from hd)
      rw [Nat.add_mul,Nat.one_mul] at s
      simp only [Prod.snd] at *
      omega
termination_by (Finset.univ \ seen).card
decreasing_by exact add_fresh_decreasing _ (by assumption)

theorem run_optimal (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (G : Finset E) (root : Fin n) (seen : Finset (Fin n)) (keys : Keys n E) (chosen : Finset E)
    (hm : MatrixValid ends w G matrix) (kv : KeysValid ends w G seen keys)
    (inv : PrimInvariant ends root seen chosen)
    (opt : ∃ T, Optimal ends w G T ∧ chosen ⊆ T) :
    Optimal ends w G (run ends matrix w seen keys chosen).1 := by
  obtain ⟨T,ht,htsub⟩ := opt
  have b := least_best kv
  rw [run.eq_def]
  split
  next stop =>
    rw [stop] at b
    have internal : ∀ e ∈ G, (ends e).1 ∈ seen ↔ (ends e).2 ∈ seen := by
      intro e he
      apply (crossing_false_iff _ _ _).mp
      apply Bool.eq_false_iff.mpr
      exact fun yes => b e ⟨he,(crossing_cut _ _ _).mp yes⟩
    have all (x : Fin n) : x ∈ seen := by
      obtain ⟨vs,walk⟩ := (ht.2.1.1 root x).mono ht.1
      exact (walk.side seen internal).mp inv.root_seen
    have co : Connected ends chosen := fun x y =>
      (inv.reached x (all x)).symm.trans (inv.reached y (all y))
    change Optimal ends w G chosen
    exact (tree_subset_eq ht.2.1 co htsub).symm ▸ ht
  next e pick =>
    rw [pick] at b
    have hl : Light ends w G (fun x => x ∈ seen) e :=
      ⟨b.1.1,b.1.2,fun f hf hc => b.2 f ⟨hf,hc⟩⟩
    have crosses := (crossing_cut _ _ _).mpr hl.2.1
    have hf := outside_fresh ends seen crosses
    rw [dif_neg hf]
    have respects : Respects ends (fun x => x ∈ seen) chosen := by
      intro f fm fc
      obtain ⟨a,b⟩ := inv.internal f fm
      exact fc.elim (fun h => h.2 b) (fun h => h.1 a)
    exact run_optimal ends matrix w G root _ _ _ hm (relax_valid hm kv _) (inv.extend crosses)
      (safe_cut ht htsub respects hl)
termination_by (Finset.univ \ seen).card
decreasing_by exact add_fresh_decreasing _ hf

/-- Correctness and exact quadratic charge for the matrix implementation. -/
theorem prim_correct (ends : E → Fin n × Fin n) (matrix : Matrix n E) (w : E → ℤ)
    (G : Finset E) (root : Fin n) (hm : MatrixValid ends w G matrix)
    (connected : Connected ends G) :
    Optimal ends w G (prim ends matrix w root).1 ∧
      (prim ends matrix w root).2 ≤ n + n*(2*n+1) := by
  obtain ⟨T,ht⟩ := optimal_exists (w:=w) connected
  refine ⟨run_optimal ends matrix w G root _ _ _ hm (firstRow_valid hm root) (prim_start ends root)
    ⟨T,ht,Finset.empty_subset _⟩,?_⟩
  apply (run_work ends matrix w {root} _ _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  exact card_finset_fin_le _

end CLRS.SpanningTrees.PrimMatrix
