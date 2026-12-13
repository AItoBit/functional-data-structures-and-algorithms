import Mathlib.Data.List.Sort
import AllPairs.MinPlusOptimal

namespace CLRS.AllPairs.MinPlus

open CLRS.ShortestPaths CLRS.ShortestPaths.Bellman

private theorem shorten_bounded {n : ℕ} (es : List (Arc n))
    (no : ∀ i w k, k ≤ n → Bellman.Walk es i i w k → 0 ≤ w)
    {x y : Fin n} {vs : List (Fin n)} {c : ℤ} (t : Trail es x y vs c) :
    ∃ zs d, Trail es x y zs d ∧ zs.Nodup ∧ d ≤ c := by
  induction t with
  | zero x => exact ⟨[x],0,.zero _,by simp,le_rfl⟩
  | @step e y vs c em rest ih =>
    obtain ⟨zs,d,q,nd,dc⟩ := ih
    by_cases inZ : e.src ∈ zs
    · obtain ⟨pre,suf,a,b,ids,cost,left,right⟩ := q.split inZ
      have sufPos := right.length_pos
      have len := simple_bound zs nd
      rw [ids,List.length_append] at len
      have bound : (e.src :: (pre ++ [e.src])).length-1 ≤ n := by
        simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add,Nat.add_zero] at *
        omega
      have nonnegative := no e.src (e.weight+a) _ bound (Trail.step em left).walk
      rw [ids] at nd
      exact ⟨suf,b,right,(List.nodup_append.mp nd).2.1,by omega⟩
    · exact ⟨e.src::zs,e.weight+d,.step em q,List.nodup_cons.mpr ⟨inZ,nd⟩,by omega⟩

private theorem endpoint_mem {es : List (Arc n)} {x y : Fin n} {vs : List (Fin n)}
    {c : ℤ} (t : Trail es x y vs c) : y ∈ vs := by
  induction t with
  | zero => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem simple_closed_zero {es : List (Arc n)} {x : Fin n} {vs : List (Fin n)}
    {c : ℤ} (t : Trail es x x vs c) (h : vs.Nodup) : c = 0 := by
  cases t with
  | zero => rfl
  | step _ tail =>
    exact ((List.nodup_cons.mp h).1 (endpoint_mem tail)).elim

theorem finite_negative_bound (a : Matrix n) :
    NoNegativeClosed a ↔ ∀ i w k, k ≤ n → MinPlus.Walk a k i i w → 0 ≤ w := by
  refine ⟨fun h i w k _ p => h i w k p, ?_⟩
  intro small i w k path
  have h (x : Fin n) (c : ℤ) (m : ℕ) (le : m ≤ n) (p : Bellman.Walk (arcs a) x x c m) :
      0 ≤ c := small x c m le (walk_from_arcs p)
  obtain ⟨vs,walk⟩ := (walk_to_arcs path).trail
  obtain ⟨zs,d,q,nd,le⟩ := shorten_bounded (arcs a) h walk
  have eq := simple_closed_zero q nd
  omega

def negativeAt (d : Matrix n) : Bool :=
  (List.finRange n).any fun i => decide (d i i ≤ (-1 : ℤ))

theorem negativeAt_spec {a d : Matrix n} {k : ℕ} (h : Bounded a d k) :
    negativeAt d = true ↔ ∃ i cost, cost < 0 ∧ MinPlus.Walk a k i i cost := by
  unfold negativeAt
  simp only [List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨w,lt,p⟩ := (h i i (-1)).mp hi
    exact ⟨i,w,by omega,p⟩
  · rintro ⟨i,w,lt,p⟩
    exact ⟨i,(h i i (-1)).mpr ⟨w,by omega,p⟩⟩

/-- After enough squarings the diagonal detects negative cycles anywhere
in the graph. The zero diagonal permits padding without changing cost. -/
def detectNegative (a : Matrix n) : Bool := negativeAt (squares a (Nat.clog 2 n))

theorem detectNegative_iff (a : Matrix n) (diag : ∀ i, a i i = 0) :
    detectNegative a = true ↔ ¬ NoNegativeClosed a := by
  rw [detectNegative,negativeAt_spec (square_spec a _)]
  constructor
  · rintro ⟨i,c,lt,p⟩ h
    exact (not_le_of_gt lt) (h i c _ p)
  · intro hn
    rw [finite_negative_bound] at hn
    push_neg at hn
    obtain ⟨i,c,k,le,p,lt⟩ := hn
    have cap := Nat.le_pow_clog (by decide : 1 < 2) n
    have eq : k + (2^Nat.clog 2 n-k) = 2^Nat.clog 2 n := by omega
    exact ⟨i,c,lt,eq ▸ p.pad diag _⟩

/-- A monotone scan of exact walk lengths. No diagonal padding is needed
for this reference search. -/
def firstNegativeLength (a : Matrix n) : Option ℕ :=
  (List.range (n+1)).find? fun k => negativeAt (slow a k)

theorem returned_negative_length (a : Matrix n) (k : ℕ)
    (out : firstNegativeLength a = some k) :
    k ≤ n ∧ ∃ i cost, cost < 0 ∧ MinPlus.Walk a k i i cost := by
  have member : k ∈ List.range (n+1) := List.mem_of_find?_eq_some out
  have h : negativeAt (slow a k) = true := List.find?_some (p:=fun j => negativeAt (slow a j)) out
  exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp member), (negativeAt_spec (slow_spec a k)).mp h⟩

theorem firstNegativeLength_total (a : Matrix n) (h : ¬ NoNegativeClosed a) :
    ∃ k, firstNegativeLength a = some k := by
  rw [finite_negative_bound] at h
  push_neg at h
  obtain ⟨i,c,len,bound,p,lt⟩ := h
  have yes := (negativeAt_spec (slow_spec a len)).mpr ⟨i,c,lt,p⟩
  cases eq : firstNegativeLength a with
  | none =>
    have no := (List.find?_eq_none (p:=fun j => negativeAt (slow a j))).mp eq
    exact (no len (List.mem_range.mpr (by omega)) yes).elim
  | some k => exact ⟨k,rfl⟩

theorem firstNegativeLength_minimal (a : Matrix n) (k : ℕ)
    (out : firstNegativeLength a = some k) :
    ∀ l i c, c < 0 → MinPlus.Walk a l i i c → k ≤ l := by
  intro l i c lt walk
  by_contra! h
  have ⟨bound,_⟩ := returned_negative_length a k out
  have yes := (negativeAt_spec (slow_spec a l)).mpr ⟨i,c,lt,walk⟩
  obtain ⟨_,before,after,eq,no⟩ :=
    (List.find?_eq_some_iff_append (p:=fun j => negativeAt (slow a j))).mp out
  have order : (before ++ k::after).Pairwise (· < ·) := by
    rw [← eq]
    exact List.sorted_lt_range _
  have mem : l ∈ before ++ k::after := by
    rw [← eq]
    exact List.mem_range.mpr (by omega)
  rcases List.mem_append.mp mem with prior | later
  · have ne := no l prior
    simp [yes] at ne
  · rcases List.mem_cons.mp later with rfl | later
    · omega
    · exact (lt_asymm h ((List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ later))

end CLRS.AllPairs.MinPlus
