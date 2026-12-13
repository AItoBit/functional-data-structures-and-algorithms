import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

namespace CLRS.MaximumFlow

def pathArcs (source : V) : List V → List (V × V)
  | [] => []
  | v :: tail => (source,v) :: pathArcs v tail

def pathEnd (source : V) : List V → V
  | [] => source
  | v :: tail => pathEnd v tail

theorem pathArcs_src_mem {s u v : V} {xs : List V}
    (h : (u,v) ∈ pathArcs s xs) : u ∈ s :: xs := by
  induction xs generalizing s with
  | nil => simp [pathArcs] at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e | et
    · exact List.mem_cons.mpr (.inl (congrArg Prod.fst e))
    · exact List.mem_cons_of_mem _ (ih et)

theorem pathArcs_dst_mem {s u v : V} {xs : List V}
    (h : (u,v) ∈ pathArcs s xs) : v ∈ xs := by
  induction xs generalizing s with
  | nil => simp [pathArcs] at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e | et
    · exact List.mem_cons.mpr (.inl (congrArg Prod.snd e))
    · exact List.mem_cons_of_mem _ (ih et)

theorem pathArcs_head_fresh {s v : V} {xs : List V}
    (h : (s::v::xs).Nodup) : (s,v) ∉ pathArcs v xs :=
  fun p => (List.nodup_cons.mp h).1 (pathArcs_src_mem p)

theorem pathArcs_noReverse {s u v : V} {xs : List V}
    (h : (s::xs).Nodup) (arc : (u,v) ∈ pathArcs s xs) :
    (v,u) ∉ pathArcs s xs := by
  induction xs generalizing s with
  | nil => simp [pathArcs] at arc
  | cons a xs ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp h
    intro rev
    rcases List.mem_cons.mp arc with e | arc <;>
      rcases List.mem_cons.mp rev with f | rev
    · have eq : s = a := (congrArg Prod.fst e).symm.trans (congrArg Prod.snd f)
      exact fresh (List.mem_cons.mpr (.inl eq))
    · have h : u = s := congrArg Prod.fst e
      exact fresh (List.mem_cons_of_mem _ (by simpa [h] using pathArcs_dst_mem rev))
    · have h : v = s := congrArg Prod.fst f
      exact fresh (List.mem_cons_of_mem _ (by simpa [h] using pathArcs_dst_mem arc))
    · exact ih tail arc rev

theorem pathEnd_mem (s : V) (xs : List V) : pathEnd s xs ∈ s::xs := by
  induction xs generalizing s with
  | nil => simp [pathEnd]
  | cons a xs ih => exact List.mem_cons_of_mem _ (ih a)

theorem path_suffix (P : V → V → Prop) {s v : V} {xs : List V}
    (hv : v ∈ s::xs) (valid : ∀ a b, (a,b) ∈ pathArcs s xs → P a b)
    (simple : (s::xs).Nodup) :
    ∃ ys : List V, pathEnd v ys = pathEnd s xs ∧ (v::ys).Nodup ∧
        ∀ a b, (a,b) ∈ pathArcs v ys → P a b := by
  induction xs generalizing s with
  | nil =>
    have e : v = s := by simpa using hv
    subst v
    exact ⟨[], rfl, simple, valid⟩
  | cons u xs ih =>
    rcases List.mem_cons.mp hv with e | hv
    · subst v
      exact ⟨_, rfl, simple, valid⟩
    · exact ih hv (fun a b ha => valid a b (List.mem_cons_of_mem _ ha)) simple.tail

/-- Reachability relation in any residual directed graph. -/
inductive ResidualReach (P : V → V → Prop) : V → V → Prop
  | refl (a : V) : ResidualReach P a a
  | prepend : P a b → ResidualReach P b c → ResidualReach P a c

theorem ResidualReach.append {P : V → V → Prop} {u v w : V}
    (a : ResidualReach P u v) (b : ResidualReach P v w) : ResidualReach P u w := by
  induction a with
  | refl => exact b
  | prepend edge path ih => exact .prepend edge (ih b)

theorem reach_to_simple [DecidableEq V] {P : V → V → Prop} {s t : V} (h : ResidualReach P s t) :
    ∃ xs : List V, pathEnd s xs = t ∧ (s::xs).Nodup ∧
      ∀ a b, (a,b) ∈ pathArcs s xs → P a b := by
  induction h with
  | refl s => exact ⟨[], rfl, by simp, by simp [pathArcs]⟩
  | @prepend a b c edge tail ih =>
    obtain ⟨xs, eq, nd, valid⟩ := ih
    by_cases mem : a ∈ b::xs
    · obtain ⟨ys, ey, ny, vy⟩ := path_suffix P mem valid nd
      exact ⟨ys, ey.trans eq, ny, vy⟩
    · refine ⟨b::xs, eq, List.nodup_cons.mpr ⟨mem, nd⟩, ?_⟩
      intro u v h
      rcases List.mem_cons.mp h with e | rem
      · cases e
        exact edge
      · exact valid _ _ rem

theorem path_reaches {P : V → V → Prop} {s : V} {xs : List V}
    (valid : ∀ a b, (a,b) ∈ pathArcs s xs → P a b) :
    ResidualReach P s (pathEnd s xs) := by
  induction xs generalizing s with
  | nil => exact .refl _
  | cons u xs ih =>
    exact .prepend (valid _ _ (by simp [pathArcs]))
      (ih (fun a b h => valid _ _ (List.mem_cons_of_mem _ h)))

end CLRS.MaximumFlow
