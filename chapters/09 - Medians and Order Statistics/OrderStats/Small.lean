import OrderStats.SmallCut
import Mathlib.Data.List.Flatten
import Mathlib.Data.Nat.Log

/-! # Small order statistics by pairing

The key is cached at each packet. A recursive call on lower representatives
retains packet identities. Unpacking its selected half recovers both
members of each retained pair without comparing keys again. -/
namespace CLRS.OrderStats.Small

inductive Packet (β : Type*) where
  | item : β → Packet β
  | single : β → Packet β → Packet β
  | pair : β → Packet β → Packet β → Packet β

namespace Packet
variable {β : Type*}

def key : Packet β → β
  | .item x | .single x _ | .pair x _ _ => x

def expand : Packet β → List (Packet β)
  | .item x => [.item x]
  | .single _ x => [x]
  | .pair _ x y => [x,y]

def WellFormed [LE β] : Packet β → Prop
  | .item _ => True
  | .single v x => v = key x
  | .pair v x y => v = key x ∧ v ≤ key y

theorem each_ge [Preorder β] (p : Packet β) (h : WellFormed p) (a : Packet β)
    (ha : a ∈ expand p) : key p ≤ key a := by
  cases p with
  | item v => simp only [expand,List.mem_singleton] at ha; subst a; exact le_rfl
  | single v x =>
    simp [expand] at ha
    subst a
    exact h.le
  | pair v x y =>
    simp [expand] at ha
    rcases ha with rfl|rfl
    · exact h.1.le
    · exact h.2

theorem representative [Preorder β] (p : Packet β) (h : WellFormed p) :
    ∃ a ∈ expand p, key a = key p := by
  cases p with
  | item v => exact ⟨_,by simp [expand],rfl⟩
  | single v x => exact ⟨x,by simp [expand],h.symm⟩
  | pair v x y => exact ⟨x,by simp [expand],h.1.symm⟩

end Packet
open Packet
variable {β : Type*} [LinearOrder β]

def combine (x y : Packet β) : Packet β :=
  if x.key ≤ y.key then .pair x.key x y else .pair y.key y x

theorem combine_good (x y : Packet β) : (combine x y).WellFormed := by
  unfold combine
  split
  · exact ⟨rfl,by assumption⟩
  · exact ⟨rfl,le_of_not_ge (by assumption)⟩

theorem combine_perm (x y : Packet β) : (combine x y).expand.Perm [x,y] := by
  unfold combine
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

def group : List (Packet β) → List (Packet β)
  | [] => []
  | [x] => [.single x.key x]
  | x :: y :: xs => combine x y :: group xs

theorem group_length (xs : List (Packet β)) :
    (group xs).length = (xs.length+1)/2 := by
  induction xs using group.induct with
  | case1 => simp [group]
  | case2 x => simp [group]
  | case3 x y xs ih => simp only [group,List.length_cons,ih]; omega

theorem group_perm (xs : List (Packet β)) : ((group xs).flatMap expand).Perm xs := by
  induction xs using group.induct with
  | case1 => exact List.Perm.refl _
  | case2 _ => exact List.Perm.refl _
  | case3 x y xs ih =>
    exact (combine_perm x y).append ih

theorem group_good (xs : List (Packet β)) : ∀ p ∈ group xs, p.WellFormed := by
  induction xs using group.induct with
  | case1 => simp [group]
  | case2 x => simp [group,WellFormed]
  | case3 x y xs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact combine_good x y
    · exact ih p h

omit [LinearOrder β] in
theorem expand_upper (xs : List (Packet β)) : (xs.flatMap expand).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have h : p.expand.length ≤ 2 := by cases p <;> simp [expand]
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem representatives (xs : List (Packet β)) (v : β)
    (h : ∀ p ∈ xs, p.WellFormed ∧ p.key ≤ v) :
    xs.length ≤ (leKey key v (xs.flatMap expand)).length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := h p (by simp)
    obtain ⟨a,ma,ea⟩ := representative p hp.1
    have one : 1 ≤ (leKey key v p.expand).length := by
      have m : a ∈ leKey key v p.expand :=
        List.mem_filter.mpr ⟨ma,decide_eq_true (ea ▸ hp.2)⟩
      exact List.length_pos_of_mem m
    have other := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold leKey at *
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons]
    omega

theorem pivot_le_of_count {c : Cut (Packet β)} {xs : List (Packet β)} {i : ℕ} {v : β}
    (h : c.Valid key i xs) (hl : i ≤ (leKey key v xs).length) :
    c.pivot.key ≤ v := by
  by_contra! e
  have E := (h.perm.filter (fun x => decide (x.key ≤ v))).length_eq
  have none : leKey key v c.high = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha q
    exact (not_le_of_gt (e.trans_le (h.high_ge a ha))) (of_decide_eq_true q)
  have he : ¬ c.pivot.key ≤ v := not_le_of_gt e
  change (leKey key v c.join).length = (leKey key v xs).length at E
  have B : (leKey key v c.low).length ≤ c.low.length := List.length_filter_le _ _
  unfold Cut.join leKey at E
  simp only [List.filter_append,List.filter_cons,decide_eq_false he,Bool.false_eq_true,if_false] at E
  change ((leKey key v c.low) ++ (leKey key v c.high)).length = _ at E
  rw [none,List.append_nil] at E
  have hr := h.rank
  change (leKey key v c.low).length = (leKey key v xs).length at E
  omega

def keep (c : Cut (Packet β)) := (c.low ++ [c.pivot]).flatMap expand
def discard (c : Cut (Packet β)) := c.high.flatMap expand

theorem keep_bound {c : Cut (Packet β)} {i : ℕ} {xs : List (Packet β)}
    (h : c.Valid key i (group xs)) :
    i ≤ (keep c).length ∧ (keep c).length ≤ 2*i := by
  have e : (c.low ++ [c.pivot]).length = i := by simp [h.rank]
  have low := representatives (c.low ++ [c.pivot]) c.pivot.key (fun p hp => by
    have mem : p ∈ c.join := by
      rcases List.mem_append.mp hp with mg|mg
      · exact List.mem_append_left _ mg
      · simp at mg
        subst p
        simp [Cut.join]
    have w := group_good xs p (h.perm.mem_iff.mp mem)
    refine ⟨w,?_⟩
    rcases List.mem_append.mp hp with mg|mg
    · exact h.low_le p mg
    · simp at mg; subst p; exact le_rfl)
  rw [e] at low
  exact ⟨low.trans (List.length_filter_le _ _),by unfold keep; simpa only [e] using expand_upper (c.low ++ [c.pivot])⟩

theorem finish_valid {i : ℕ} {xs : List (Packet β)}
    {c d : Cut (Packet β)} (h : c.Valid key i (group xs)) (hd : d.Valid key i (keep c)) :
    (⟨d.low,d.pivot,d.high ++ discard c⟩ : Cut (Packet β)).Valid key i xs := by
  have e : (keep c ++ discard c).Perm xs := by
    have u := h.perm.flatMap_right expand
    unfold keep discard
    rw [← List.flatMap_append]
    simpa [Cut.join,keep,discard,List.append_assoc] using u.trans (group_perm xs)
  refine ⟨?_,hd.rank,hd.low_le,?_⟩
  · simpa only [Cut.join,List.append_assoc,List.cons_append] using
      (hd.perm.append_right (discard c)).trans e
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hd.high_ge a ha
    · obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp ha
      have E : p ∈ c.join := by simp [Cut.join,hp]
      have W := group_good xs p (h.perm.mem_iff.mp E)
      have aP := each_ge p W a hx
      have z (q : Packet β) (hq : q ∈ c.low ++ [c.pivot]) :
          q.WellFormed ∧ q.key ≤ a.key := by
        rcases List.mem_append.mp hq with hq|hq
        · exact ⟨group_good xs q (h.perm.mem_iff.mp (List.mem_append_left _ hq)),
            (h.low_le q hq).trans ((h.high_ge p hp).trans aP)⟩
        · simp at hq
          subst q
          exact ⟨group_good xs c.pivot (h.perm.mem_iff.mp (by simp [Cut.join])),
            (h.high_ge p hp).trans aP⟩
      have S := representatives (c.low ++ [c.pivot]) a.key z
      simp only [List.length_append,List.length_singleton,h.rank] at S
      exact pivot_le_of_count (c:=d) hd S

/-- Pair first when the requested rank is below half the size. The
cost meter counts key comparisons in grouping and in the supplied cut
oracle. Unpacking and relabeling are data movement. -/
def run (cut : List (Packet β) → ℕ → Option (Cut (Packet β)))
    (T : ℕ → ℕ) (i : ℕ) (xs : List (Packet β)) : Option (Cut (Packet β)) × ℕ :=
  if i = 0 ∨ xs.length ≤ 2*i then (cut xs i,T xs.length)
  else
    let child := run cut T i (group xs)
    match child.1 with
    | none => (none,xs.length/2 + child.2)
    | some c =>
      let ks := keep c
      ((cut ks i).map (fun d => ⟨d.low,d.pivot,d.high ++ discard c⟩),
        xs.length/2 + child.2 + T ks.length)
termination_by xs.length
decreasing_by rw [group_length]; omega

theorem run_valid (cut : List (Packet β) → ℕ → Option (Cut (Packet β)))
    (T : ℕ → ℕ) (law : ∀ xs i, 0 < i → i ≤ xs.length →
      ∃ c, cut xs i = some c ∧ c.Valid key i xs)
    {i : ℕ} {xs : List (Packet β)} (hi : 0 < i) (hl : i ≤ xs.length) :
    ∃ c, (run cut T i xs).1 = some c ∧ c.Valid key i xs := by
  by_cases hb : xs.length ≤ 2*i
  · obtain ⟨c,e,h⟩ := law xs i hi hl
    exact ⟨c,by rw [run,if_pos (Or.inr hb)]; exact e,h⟩
  · have hs : i ≤ (group xs).length := by rw [group_length]; omega
    obtain ⟨c,e,h⟩ := run_valid cut T law hi hs
    obtain ⟨d,f,hD⟩ := law (keep c) i hi (keep_bound h).1
    exact ⟨_,by rw [run, if_neg (by omega)]; dsimp only; rw [e]; dsimp only; rw [f]; rfl,finish_valid h hD⟩
termination_by xs.length
decreasing_by rw [group_length]; omega

end CLRS.OrderStats.Small
