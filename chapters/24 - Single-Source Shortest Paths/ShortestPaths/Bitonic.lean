import ShortestPaths.Properties
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm

namespace CLRS.ShortestPaths.Bitonic

open Bellman Properties
open scoped List

inductive ArcPath (n : ℕ) : Fin n → Fin n → List (Arc n) → ℤ → Prop
  | nil : ArcPath n x x [] 0
  | cons : ArcPath n e.dst z es c → ArcPath n e.src z (e::es) (e.weight+c)

theorem one_relax (d : Labels n) (e : Arc n) (c : ℤ)
    (h : Upper (d e.src) c) : Upper (relax d e e.dst) (c+e.weight) := by
  simp only [relax,if_pos rfl]
  exact (upper_best _ _ _).mpr (.inr ((upper_extend _ _ _).mpr h))

theorem schedule_upper {n : ℕ} {a b : List (Arc n)} (sub : a <+ b) {s v : Fin n} {c : ℤ}
    (walk : ArcPath n s v a c) (d : Labels n) (w : ℤ) (source : Upper (d s) w) :
    Upper (pass b d v) (w+c) := by
  induction sub generalizing s v c d w with
  | slnil =>
    cases walk
    simpa [pass] using source
  | cons e _ ih =>
    exact ih walk (relax d e) w (relax_upper d e s w source)
  | cons₂ e sub ih =>
    cases walk with
    | cons h =>
      have q := ih h (relax d e) (w+e.weight) (one_relax d e w source)
      simpa [pass,Int.add_assoc] using q

def ascending (es : List (Arc n)) : List (Arc n) :=
  es.mergeSort fun x y => x.weight ≤ y.weight

def sweepOrder (es : List (Arc n)) : List (Arc n) :=
  ascending es ++ (ascending es).reverse ++ ascending es ++ (ascending es).reverse

def run (es : List (Arc n)) (s : Fin n) : Labels n := pass (sweepOrder es) (initial s)

def Up (xs : List (Arc n)) : Prop := xs.Pairwise (fun a b => a.weight < b.weight)
def Down (xs : List (Arc n)) : Prop := xs.Pairwise (fun a b => b.weight < a.weight)

def RotatedPeak (xs : List (Arc n)) : Prop :=
  ∃ up down k, Up up ∧ Down down ∧ xs = (up++down).drop k ++ (up++down).take k

private theorem matching_sublist {α : Type} [DecidableEq α] (w : α → ℤ)
    {xs ys : List α} (sx : xs.Pairwise (fun a b => w a < w b))
    (sy : ys.Pairwise (fun a b => w a ≤ w b))
    (inYs : ∀ a ∈ xs, a ∈ ys) : xs <+ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons x xs => exact (by simpa using inYs x List.mem_cons_self : False).elim
  | cons y ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      obtain ⟨hl,st⟩ := List.pairwise_cons.mp sx
      obtain ⟨hr,ysOrd⟩ := List.pairwise_cons.mp sy
      by_cases eq : x = y
      · subst y
        apply List.Sublist.cons₂
        apply ih st ysOrd
        intro a ha
        rcases List.mem_cons.mp (inYs a (List.mem_cons_of_mem _ ha)) with eq | ha'
        · subst a
          exact (lt_irrefl _ (hl _ ha)).elim
        · exact ha'
      · apply List.Sublist.cons
        apply ih sx ysOrd
        intro a ha
        rcases List.mem_cons.mp (inYs a ha) with ay | ah
        · subst a
          have xt : x ∈ ys := (List.mem_cons.mp (inYs _ List.mem_cons_self)).resolve_left eq
          rcases List.mem_cons.mp ha with ax | atail
          · exact (eq ax.symm).elim
          · exact (not_lt_of_ge (hr _ xt) (hl _ atail)).elim
        · exact ah

theorem asc_sublist (es xs : List (Arc n))
    (ord : Up xs) (mem : ∀ a ∈ xs, a ∈ es) : xs <+ ascending es := by
  let r : Arc n → Arc n → Prop := fun a b => a.weight ≤ b.weight
  letI : IsTotal (Arc n) r := ⟨fun a b => le_total a.weight b.weight⟩
  letI : IsTrans (Arc n) r := ⟨fun _ _ _ => le_trans⟩
  have p := List.mergeSort_perm es (fun x y : Arc n => decide (x.weight ≤ y.weight))
  have s : (ascending es).Pairwise r := List.sorted_mergeSort' (r:=r) es
  exact matching_sublist Arc.weight ord s (fun z hz => p.mem_iff.mpr (mem z hz))

theorem desc_sublist (es xs : List (Arc n))
    (ord : Down xs) (mem : ∀ a ∈ xs, a ∈ es) : xs <+ (ascending es).reverse := by
  have q : Up xs.reverse := (List.pairwise_reverse.mpr ord)
  simpa using (asc_sublist es xs.reverse q (fun a ha => mem a (by simpa using ha))).reverse

theorem bitonic_schedule (es xs : List (Arc n))
    (peak : RotatedPeak xs) (mem : ∀ a ∈ xs, a ∈ es) :
    xs <+ sweepOrder es := by
  obtain ⟨up,down,k,hu,hd,rfl⟩ := peak
  by_cases hk : k ≤ up.length
  · rw [List.drop_append_of_le_length hk,List.take_append_of_le_length hk] at mem ⊢
    have a := asc_sublist es (up.drop k) (hu.sublist (List.drop_sublist _ _))
      (fun z hz => mem z (by simp [hz]))
    have b := desc_sublist es down hd (fun z hz => mem z (by simp [hz]))
    have c := asc_sublist es (up.take k) (hu.sublist (List.take_sublist _ _))
      (fun z hz => mem z (by simp [hz]))
    simpa [sweepOrder,List.append_assoc] using
      ((a.append b).append c).append (List.nil_sublist (ascending es).reverse)
  · let j := k-up.length
    have eq : k = up.length+j := by dsimp [j]; omega
    rw [eq,List.drop_append,List.take_append] at mem ⊢
    have a := desc_sublist es (down.drop j) (hd.sublist (List.drop_sublist _ _))
      (fun z hz => mem z (by simp [hz]))
    have b := asc_sublist es up hu (fun z hz => mem z (by simp [hz]))
    have c := desc_sublist es (down.take j) (hd.sublist (List.take_sublist _ _))
      (fun z hz => mem z (by simp [hz]))
    simpa [sweepOrder,List.append_assoc] using
      (((List.nil_sublist (ascending es)).append a).append b).append c

/-- Four passes suffice once a shortest path has the promised bitonic
weight order. Sorting dominates the four linear relaxation sweeps. -/
theorem run_exact (es : List (Arc n)) (s v : Fin n) (c : ℤ) (xs : List (Arc n))
   
    (peak : RotatedPeak xs) (mem : ∀ a ∈ xs, a ∈ es)
    (walk : ArcPath n s v xs c) (optimal : Shortest es s v c) :
    run es s v = some c := by
  have p := List.mergeSort_perm es (fun x y : Arc n => decide (x.weight ≤ y.weight))
  have hs : ∀ e ∈ sweepOrder es, e ∈ es := by
    intro e h
    apply p.mem_iff.mp
    simpa [sweepOrder,ascending] using h
  have h := schedule_upper (bitonic_schedule es xs peak mem) walk (initial s) 0 (by simp [initial])
  obtain ⟨w,eq,le⟩ := h
  have sound := fold_sound hs (init_sound es s)
  obtain ⟨k,path⟩ := sound v w eq
  have ge := optimal.2 w k path
  have same : w = c := by omega
  simpa [run,same] using eq

end CLRS.ShortestPaths.Bitonic
