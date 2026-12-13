import ComputationalGeometry.Graham
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.LinearCombination

namespace CLRS.ComputationalGeometry.Graham

universe u v
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def sortBy {A : Type u} {B : Type v} [LinearOrder B] (key : A → B) (l : List A) : List A :=
  l.mergeSort fun a b => decide (key a ≤ key b)

theorem sortBy_perm {A : Type u} {B : Type v} [LinearOrder B] (key : A → B) (l : List A) :
    (sortBy key l).Perm l := List.mergeSort_perm _ _

theorem sortBy_sorted {A : Type u} {B : Type v} [LinearOrder B] (key : A → B) (l : List A) :
    (sortBy key l).Pairwise (fun a b => key a ≤ key b) := by
  unfold sortBy
  apply List.Pairwise.imp (fun h => of_decide_eq_true h)
  apply List.sorted_mergeSort
  · intro a b c h j
    exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true j))
  · intro a b
    simpa using le_total (key a) (key b)

def bottomKey (a : Point K) : K ×ₗ K := toLex (a.2,a.1)

def GoodRay (p a : Point K) := p.2 < a.2 ∨ p.2=a.2 ∧ p.1<a.1

theorem goodRay_of_key {p a : Point K} (h : bottomKey p ≤ bottomKey a) (ne : a ≠ p) :
    GoodRay p a := by
  rcases Prod.Lex.toLex_le_toLex.mp h with y | ⟨y,x⟩
  · exact Or.inl y
  · refine Or.inr ⟨y,lt_of_le_of_ne x ?_⟩
    exact fun eq => ne (Prod.ext eq.symm y.symm)

def dy (p a : Point K) : K := a.2-p.2

def dx (p a : Point K) : K := a.1-p.1

def angleKey (p a : Point K) : ℕ ×ₗ K :=
  if dy p a = 0 then toLex (0,0) else toLex (1,-dx p a / dy p a)

def radiusKey (p a : Point K) : K :=
  if dy p a = 0 then dx p a else dy p a

def rayKey (p a : Point K) : (ℕ ×ₗ K) ×ₗ K := toLex (angleKey p a, radiusKey p a)

theorem goodRay_cases {p a : Point K} (h : GoodRay p a) :
    0 < dy p a ∨ dy p a = 0 ∧ 0 < dx p a := by
  rcases h with h | ⟨y,x⟩
  · exact Or.inl (sub_pos.mpr h)
  · exact Or.inr ⟨sub_eq_zero.mpr y.symm,sub_pos.mpr x⟩

theorem angle_turn {p a b : Point K} (ga : GoodRay p a) (gb : GoodRay p b)
    (lt : angleKey p a < angleKey p b) : 0 < orient p a b := by
  change 0 < dx p a * dy p b - dy p a * dx p b
  rcases goodRay_cases ga with ya | ⟨ya,xa⟩ <;>
    rcases goodRay_cases gb with yb | ⟨yb,xb⟩
  · simp only [angleKey,if_neg ya.ne',if_neg yb.ne',Prod.Lex.toLex_lt_toLex] at lt
    have div : -dx p a / dy p a < -dx p b / dy p b := by simpa using lt
    have prod := (div_lt_div_iff₀ ya yb).mp div
    rw [neg_mul,neg_mul,neg_lt_neg_iff] at prod
    rw [mul_comm (dy p a)]
    exact sub_pos.mpr prod
  · have impossible : toLex ((1 : ℕ),-dx p a / dy p a) < toLex (0,0) := by
      simpa only [angleKey,if_pos yb,if_neg ya.ne'] using lt
    rcases Prod.Lex.toLex_lt_toLex.mp impossible with bad | ⟨bad,_⟩ <;> omega
  · rw [ya,zero_mul,sub_zero]
    exact mul_pos xa yb
  · simp [angleKey,ya,yb] at lt

/-- All but the last point of every equal-angle run are discarded. -/
def trim (p : Point K) : List (Point K) → List (Point K)
  | a::b::t => if angleKey p a = angleKey p b then trim p (b::t) else a :: trim p (b::t)
  | l => l

theorem trim_subset (p : Point K) (l : List (Point K)) :
    ∀ x ∈ trim p l, x ∈ l := by
  induction l with
  | nil => simp [trim]
  | cons a l ih =>
    cases l with
    | nil => simp [trim]
    | cons b t =>
      rw [trim]
      split
      · exact fun x hx => List.mem_cons_of_mem _ (ih x hx)
      · intro x hx
        exact (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (ih x h))

theorem trim_strict (p : Point K) (l : List (Point K))
    (h : l.Pairwise (fun a b => rayKey p a ≤ rayKey p b)) :
    (trim p l).Pairwise (fun a b => angleKey p a < angleKey p b) := by
  induction l with
  | nil => simp [trim]
  | cons a l ih =>
    cases l with
    | nil => simp [trim]
    | cons b t =>
      have ab := (List.pairwise_cons.mp h).1 b (by simp)
      have rest := (List.pairwise_cons.mp h).2
      rw [trim]
      split
      · exact ih rest
      · rename_i ne
        apply List.pairwise_cons.mpr
        refine ⟨fun x hx => ?_,ih rest⟩
        have a_b := (Prod.Lex.monotone_fst_ofLex ab)
        have b_x : angleKey p b ≤ angleKey p x := by
          rcases List.mem_cons.mp (trim_subset p (b::t) x hx) with rfl | hx
          · exact le_rfl
          · exact Prod.Lex.monotone_fst_ofLex ((List.pairwise_cons.mp rest).1 x hx)
        exact (lt_of_le_of_ne a_b ne).trans_le b_x

theorem trim_covers (p : Point K) (l : List (Point K))
    (h : l.Pairwise (fun a b => rayKey p a ≤ rayKey p b)) :
    ∀ x ∈ l, ∃ y ∈ trim p l, angleKey p x = angleKey p y ∧ radiusKey p x ≤ radiusKey p y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      intro x hx
      have e := List.mem_singleton.mp hx
      subst x
      exact ⟨a,by simp [trim],rfl,le_rfl⟩
    | cons b t =>
      intro x hx
      have rest := (List.pairwise_cons.mp h).2
      have ab := (List.pairwise_cons.mp h).1 b (by simp)
      rw [trim]
      split
      · rename_i eq
        rcases List.mem_cons.mp hx with rfl | hr
        · obtain ⟨y,hy,ey,ry⟩ := ih rest b (by simp)
          have rad : radiusKey p x ≤ radiusKey p b := by
            rcases Prod.Lex.toLex_le_toLex.mp ab with lt | ⟨_,rad⟩
            · exact False.elim (ne_of_lt lt eq)
            · exact rad
          exact ⟨y,hy,eq.trans ey,rad.trans ry⟩
        · exact ih rest x hr
      · rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨x,by simp,rfl,le_rfl⟩
        · obtain ⟨y,hy,ey,ry⟩ := ih rest x hr
          exact ⟨y,List.mem_cons_of_mem _ hy,ey,ry⟩

theorem onRayConvex {s : Set (Point K)} (conv : Convex K s) {p a b : Point K}
    (gp : p ∈ s) (hb : b ∈ s) (ga : GoodRay p a) (gb : GoodRay p b)
    (same : angleKey p a = angleKey p b) (near : radiusKey p a ≤ radiusKey p b) :
    a ∈ s := by
  have affine {t : K} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hx : dx p a = t * dx p b)
      (hy : dy p a = t * dy p b) : a ∈ s := by
    have eq : (1-t) • p + t • b = a := by
      apply Prod.ext
      · change (1-t)*p.1+t*b.1=a.1
        unfold dx at hx
        linear_combination -hx
      · change (1-t)*p.2+t*b.2=a.2
        unfold dy at hy
        linear_combination -hy
    rw [← eq]
    exact conv gp hb (sub_nonneg.mpr t1) t0 (by ring)
  rcases goodRay_cases ga with ya | ⟨ya,xa⟩ <;>
    rcases goodRay_cases gb with yb | ⟨yb,xb⟩
  · have eq : -dx p a / dy p a = -dx p b / dy p b := by
      have h := congrArg (fun k : ℕ ×ₗ K => (ofLex k).2) same
      simpa [angleKey,ya.ne',yb.ne'] using h
    have near : dy p a ≤ dy p b := by simpa [radiusKey,ya.ne',yb.ne'] using near
    let t := dy p a / dy p b
    apply affine (div_nonneg ya.le yb.le) ((div_le_iff₀ yb).mpr (by simpa using near))
    · have cross := (div_eq_div_iff ya.ne' yb.ne').mp eq
      rw [neg_mul,neg_mul,neg_inj] at cross
      rw [div_mul_eq_mul_div,eq_div_iff yb.ne',cross,mul_comm]
    · rw [div_mul_cancel₀ _ yb.ne']
  · have h := congrArg (fun k : ℕ ×ₗ K => (ofLex k).1) same
    simp [angleKey,ya.ne',yb] at h
  · have h := congrArg (fun k : ℕ ×ₗ K => (ofLex k).1) same
    simp [angleKey,ya,yb.ne'] at h
  · have near : dx p a ≤ dx p b := by simpa [radiusKey,ya,yb] using near
    let t := dx p a / dx p b
    apply affine (div_nonneg xa.le xb.le) ((div_le_iff₀ xb).mpr (by simpa using near))
    · rw [div_mul_cancel₀ _ xb.ne']
    · simp [ya,yb]

theorem trim_hull (p : Point K) (l : List (Point K))
    (h : l.Pairwise (fun a b => rayKey p a ≤ rayKey p b))
    (good : ∀ x ∈ l, GoodRay p x) :
    hull (p :: trim p l) = hull (p :: l) := by
  apply Set.Subset.antisymm
  · apply hull_min (convex_hull _)
    intro x hx
    apply hull_mem_of_mem
    exact (List.mem_cons.mp hx).elim (fun e => List.mem_cons.mpr (Or.inl e))
      (fun hm => List.mem_cons_of_mem _ (trim_subset p l x hm))
  · apply hull_min (convex_hull _)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hull_mem_of_mem (by simp)
    · obtain ⟨y,hy,ang,rad⟩ := trim_covers p l h x hx
      exact onRayConvex (convex_hull _) (hull_mem_of_mem (by simp))
        (hull_mem_of_mem (List.mem_cons_of_mem _ hy)) (good x hx)
        (good y (trim_subset p l y hy)) ang rad

def prepare (p : Point K) (l : List (Point K)) : List (Point K) :=
  trim p (sortBy (rayKey p) (l.filter fun q => decide (q ≠ p)))

theorem prepare_correct (p : Point K) (l : List (Point K))
    (minimum : ∀ q ∈ l, bottomKey p ≤ bottomKey q) :
    (prepare p l).Pairwise (fun a b => 0 < orient p a b) ∧
      hull (p::prepare p l) = hull (p::l) := by
  let filtered := l.filter fun q => decide (q ≠ p)
  let sorted := sortBy (rayKey p) filtered
  have order := sortBy_sorted (rayKey p) filtered
  have perm := sortBy_perm (rayKey p) filtered
  have good (x : Point K) (hx : x ∈ sorted) : GoodRay p x := by
    have e := List.mem_filter.mp (perm.mem_iff.mp hx)
    exact goodRay_of_key (minimum x e.1) (of_decide_eq_true e.2)
  constructor
  · have sortedTurns := trim_strict p sorted order
    rw [List.pairwise_iff_getElem] at sortedTurns ⊢
    intro i j hi hj lt
    have gi := good (trim p sorted)[i] (trim_subset p sorted _ (List.getElem_mem hi))
    have gj := good (trim p sorted)[j] (trim_subset p sorted _ (List.getElem_mem hj))
    exact angle_turn gi gj (sortedTurns i j hi hj lt)
  · change hull (p::trim p sorted) = hull (p::l)
    rw [trim_hull p sorted order good]
    apply hull_congr
    intro x
    simp only [List.mem_cons]
    have pm : x ∈ sorted ↔ x ∈ filtered := perm.mem_iff
    rw [pm]
    dsimp [filtered]
    simp only [List.mem_filter,decide_eq_true_eq]
    tauto

/-- Exact rational/ordered-field Graham scan, with endpoints retained on
degenerate collinear input. -/
def run (points : List (Point K)) : List (Point K) :=
  match sortBy bottomKey points with
  | [] => []
  | p::rest => scanSorted p (prepare p rest)

theorem run_hull (points : List (Point K)) :
    hull (run points) = hull points := by
  have perm := sortBy_perm bottomKey points
  have sorted := sortBy_sorted bottomKey points
  unfold run
  split
  · rename_i eq
    rw [eq] at perm
    exact hull_congr (fun _ => perm.mem_iff)
  · rename_i p rest eq
    rw [eq] at perm sorted
    have result := prepare_correct p rest (List.pairwise_cons.mp sorted).1
    rw [scanSorted_hull p _ result.1,result.2]
    exact hull_congr (fun _ => perm.mem_iff)

end CLRS.ComputationalGeometry.Graham
