import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-! # Problem 8-4 · Water jugs

The red and blue identifiers can have different types. Capacities are used
to specify correctness and to interpret the cross-color comparison oracle.
-/
namespace CLRS.Linear.Jugs

variable {R B : Type*}

structure Inputs (rv : R → ℕ) (bv : B → ℕ) (rs : List R) (bs : List B) : Prop where
  reds : (rs.map rv).Nodup
  blues : (bs.map bv).Nodup
  same : (rs.map rv).Perm (bs.map bv)

def Matched (rv : R → ℕ) (bv : B → ℕ) (rs : List R) (bs : List B)
    (out : List (R × B)) : Prop :=
  (out.map Prod.fst).Perm rs ∧ (out.map Prod.snd).Perm bs ∧
  ∀ p ∈ out, rv p.1 = bv p.2

def cross (rv : R → ℕ) (bv : B → ℕ) (r : R) (b : B) : Ordering :=
  compare (rv r) (bv b)

/-- Try every red-blue pair. Its two nested traversals perform exactly
one comparison for every pair, even after finding a match. -/
def brute (test : R → B → Ordering) (rs : List R) (bs : List B) : List (R × B) × ℕ :=
  (rs.flatMap fun r => ((bs.filter fun b => test r b == .eq).map fun b => (r,b)),
    rs.length * bs.length)

theorem eq_cross (rv : R → ℕ) (bv : B → ℕ) (r : R) (b : B) :
    cross rv bv r b = .eq ↔ rv r = bv b := by simp [cross]

theorem left_match (rv : R → ℕ) (bv : B → ℕ) (rs : List R) (bs : List B)
    (input : Inputs rv bv rs bs) (r : R) (hr : r ∈ rs) :
    ∃ b, (bs.filter fun b => cross rv bv r b == .eq) = [b] := by
  have hm := input.same.mem_iff.mp (List.mem_map_of_mem hr)
  obtain ⟨b,hb,hv⟩ := List.mem_map.mp hm
  let L := bs.filter fun b => cross rv bv r b == .eq
  have hL : b ∈ L := by simp [L,hb,eq_cross,hv]
  have sub : (L.map bv).Sublist (bs.map bv) := (List.filter_sublist ..).map _
  have unique (c : B) (hc : c ∈ L) : c = b := by
    have hc' := List.mem_filter.mp hc
    have hv' : rv r = bv c := by simpa [eq_cross] using hc'.2
    exact ((List.nodup_map_iff_inj_on input.blues.of_map).mp input.blues) c hc'.1 b hb (hv'.symm.trans hv.symm)
  have nd := sub.nodup input.blues
  have ndL := nd.of_map
  cases h : L with
  | nil => simp [h] at hL
  | cons c cs =>
    have e : c = b := unique c (by simp [h])
    subst c
    have em : cs = [] := by
      cases cs with
      | nil => rfl
      | cons d ds =>
        have e := unique d (by simp [h])
        subst d
        simp [h] at ndL
    exact ⟨b, h.trans (congrArg (b :: ·) em)⟩


theorem matched_of_red {rv : R → ℕ} {bv : B → ℕ} {rs : List R} {bs : List B}
    (input : Inputs rv bv rs bs) (out : List (R × B))
    (p : (out.map Prod.fst).Perm rs)
    (blues : ∀ q ∈ out, q.2 ∈ bs) (ok : ∀ q ∈ out, rv q.1 = bv q.2) :
    Matched rv bv rs bs out := by
  have e : (out.map Prod.snd).map bv = (out.map Prod.fst).map rv := by
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => (ok q hq).symm
  have bp := (p.map rv).trans input.same
  rw [← e] at bp
  have nd := (bp.nodup_iff.mpr input.blues).of_map
  have sub := nd.subperm (show (out.map Prod.snd) ⊆ bs from fun a ha => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact blues q hq)
  exact ⟨p,sub.perm_of_length_le (by simpa using bp.length_eq.ge),ok⟩

theorem brute_correct (rv : R → ℕ) (bv : B → ℕ) (rs : List R) (bs : List B)
    (input : Inputs rv bv rs bs) :
    let out := brute (cross rv bv) rs bs
    Matched rv bv rs bs out.1 ∧ out.2 = rs.length^2 := by
  have left (xs : List R) (h : xs ⊆ rs) :
      ((brute (cross rv bv) xs bs).1.map Prod.fst) = xs := by
    induction xs with
    | nil => rfl
    | cons r ys ih =>
      obtain ⟨b,hb⟩ := left_match rv bv rs bs input r (h (by simp))
      simp only [brute,List.flatMap_cons,hb,List.map_append,List.map_cons,List.map_nil,
        List.singleton_append]
      exact congrArg (r :: ·) (ih (fun _ hx => h (List.mem_cons_of_mem _ hx)))
  refine ⟨matched_of_red input _ (by rw [left rs (fun _ hx => hx)]) ?_ ?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact (List.mem_filter.mp hb).1
  · intro q hq
    obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    simpa [eq_cross] using (List.mem_filter.mp hb).2
  · have e := input.same.length_eq
    simp only [List.length_map] at e
    simp [brute,Nat.pow_succ,← e]

end CLRS.Linear.Jugs
