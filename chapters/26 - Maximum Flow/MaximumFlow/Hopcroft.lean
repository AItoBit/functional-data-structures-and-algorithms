import MaximumFlow.Matching
import Mathlib.Data.List.Nodup

/-! Alternating paths and batching for CLRS problem 26-6. -/
namespace CLRS.MaximumFlow.Hopcroft

open Matching

variable {L R : Type} [DecidableEq L] [DecidableEq R]

/-- Every pair is an edge inserted by the path. The intervening edges
connect the right endpoint of each pair to the next left endpoint. -/
def removed : List (L × R) → List (L × R)
  | a :: b :: xs => (b.1, a.2) :: removed (b :: xs)
  | _ => []

structure Augmenting (g m : Finset (L × R)) (p : List (L × R)) : Prop where
  nonempty : p ≠ []
  simpleLeft : (p.map Prod.fst).Nodup
  simpleRight : (p.map Prod.snd).Nodup
  add : ∀ e ∈ p, e ∈ g ∧ e ∉ m
  remove : ∀ e ∈ removed p, e ∈ m
  freeStart : ∀ a ∈ p.head?, ∀ e ∈ m, e.1 ≠ a.1
  freeEnd : ∀ a ∈ p.getLast?, ∀ e ∈ m, e.2 ≠ a.2

instance (g m : Finset (L × R)) (p : List (L × R)) : Decidable (Augmenting g m p) := by
  let q := p ≠ [] ∧ (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
    (∀ e ∈ p, e ∈ g ∧ e ∉ m) ∧ (∀ e ∈ removed p, e ∈ m) ∧
    (∀ a ∈ p.head?, ∀ e ∈ m, e.1 ≠ a.1) ∧
    (∀ a ∈ p.getLast?, ∀ e ∈ m, e.2 ≠ a.2)
  have heq : Augmenting g m p ↔ q :=
    ⟨fun h => ⟨h.nonempty, h.simpleLeft, h.simpleRight, h.add, h.remove, h.freeStart, h.freeEnd⟩,
      fun ⟨a,b,c,d,e,f,h⟩ => ⟨a,b,c,d,e,f,h⟩⟩
  letI : Decidable q := by dsimp [q]; infer_instance
  exact decidable_of_iff q heq.symm

def flip (m : Finset (L × R)) (p : List (L × R)) : Finset (L × R) :=
  (m \ (removed p).toFinset) ∪ p.toFinset

/-- All simple paths fit within the number of available graph edges. -/
def words (edges : List (L × R)) : ℕ → List (List (L × R))
  | 0 => [[]]
  | k+1 => edges.flatMap fun e => (words edges k).map (e :: ·)

/-- Finite reference enumeration of all shortest paths for one phase. -/
def shortest (edges : List (L × R)) (m : Finset (L × R)) : List (List (L × R)) :=
  ((List.range (edges.length + 1)).map fun k =>
    (words edges k).filter (fun p => decide (Augmenting edges.toFinset m p)))
    |>.find? (fun paths => !paths.isEmpty) |>.getD []

def compatible (p q : List (L × R)) : Bool :=
  decide (∀ a ∈ p, ∀ b ∈ q, a.1 ≠ b.1 ∧ a.2 ≠ b.2)

def batch : List (List (L × R)) → List (List (L × R)) → List (List (L × R))
  | [], acc => acc
  | p :: ps, acc => batch ps (if acc.all (compatible p) then p :: acc else acc)

def phase (edges : List (L × R)) (m : Finset (L × R)) : Finset (L × R) :=
  (batch (shortest edges m) []).foldl flip m

def run (edges : List (L × R)) : Finset (L × R) :=
  (List.range edges.length).foldl (fun m _ => phase edges m) ∅

theorem removed_right (p : List (L × R)) :
    (removed p).map Prod.snd = (p.map Prod.snd).dropLast := by
  match p with
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs =>
    cases a
    cases b
    simp [removed, removed_right (_ :: xs)]

theorem removed_left (p : List (L × R)) :
    (removed p).map Prod.fst = (p.map Prod.fst).tail := by
  match p with
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs =>
    cases a
    cases b
    simp [removed, removed_left (_ :: xs)]

theorem conflicts_removed {g m : Finset (L × R)} {p : List (L × R)}
    (hp : Augmenting g m p) (hm : IsMatching m) {a b : L × R}
    (ha : a ∈ p) (hb : b ∈ m) (h : a.1 = b.1 ∨ a.2 = b.2) : b ∈ removed p := by
  rcases h with hl | hr
  · cases p with
    | nil => simp at ha
    | cons c cs =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact False.elim (hp.freeStart a (by simp) b hb hl.symm)
      · have hv : a.1 ∈ (removed (c :: cs)).map Prod.fst := by
          rw [removed_left]
          exact List.mem_map.mpr ⟨a, ha, rfl⟩
        obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hv
        exact (hm z (hp.remove z hz) b hb (.inl (hzv.trans hl))) ▸ hz
  · have hn := hp.nonempty
    have he : p.getLast hn ∈ p.getLast? := by simp [List.getLast?_eq_getLast_of_ne_nil hn]
    rw [← List.dropLast_append_getLast hn, List.mem_append] at ha
    rcases ha with ha | ha
    · have hv : a.2 ∈ (removed p).map Prod.snd := by
        rw [removed_right, ← List.map_dropLast]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
      obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hv
      exact (hm z (hp.remove z hz) b hb (.inr (hzv.trans hr))) ▸ hz
    · rw [List.mem_singleton] at ha
      exact False.elim (hp.freeEnd _ he b hb (hr.symm.trans (congrArg Prod.snd ha)))

theorem flip_matching {g m : Finset (L × R)} {p : List (L × R)}
    (hp : Augmenting g m p) (hm : IsMatching m) : IsMatching (flip m p) := by
  have hn := List.Nodup.of_map _ hp.simpleLeft
  have hl := (List.nodup_map_iff_inj_on hn).mp hp.simpleLeft
  have hr := (List.nodup_map_iff_inj_on hn).mp hp.simpleRight
  intro a ha b hb hc
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hb with hb | hb
  · exact hm a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hc
  · obtain ⟨ha, han⟩ := Finset.mem_sdiff.mp ha
    exact False.elim (han (List.mem_toFinset.mpr
      (conflicts_removed hp hm (List.mem_toFinset.mp hb) ha
        (hc.elim (fun h => .inl h.symm) (fun h => .inr h.symm)))))
  · obtain ⟨hb, hbn⟩ := Finset.mem_sdiff.mp hb
    exact False.elim (hbn (List.mem_toFinset.mpr
      (conflicts_removed hp hm (List.mem_toFinset.mp ha) hb hc)))
  · rcases hc with h | h
    · exact hl a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) h
    · exact hr a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) h

theorem flip_card {g m : Finset (L × R)} {p : List (L × R)} (hp : Augmenting g m p) :
    (flip m p).card = m.card + 1 := by
  have ha : p.Nodup := List.Nodup.of_map _ hp.simpleLeft
  have hd : (removed p).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [removed_left]
    exact hp.simpleLeft.tail
  have hs : (removed p).toFinset ⊆ m := fun e he => hp.remove e (List.mem_toFinset.mp he)
  have hdis : Disjoint (m \ (removed p).toFinset) p.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (hp.add a (List.mem_toFinset.mp hb)).2 (Finset.mem_sdiff.mp ha).1
  unfold flip
  rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff hs,
    List.toFinset_card_of_nodup ha, List.toFinset_card_of_nodup hd]
  have hlen := congrArg List.length (removed_left p)
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hd] at hbound
  simp at hlen
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.nonempty
  omega

theorem left_of_removed {p : List (L × R)} {a : L × R} (ha : a ∈ removed p) :
    ∃ b ∈ p, b.1 = a.1 := by
  apply List.mem_map.mp
  apply List.tail_subset
  rw [← removed_left]
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem right_of_removed {p : List (L × R)} {a : L × R} (ha : a ∈ removed p) :
    ∃ b ∈ p, b.2 = a.2 := by
  apply List.mem_map.mp
  apply List.dropLast_subset
  rw [← removed_right]
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem disjoint_paths_preserve {g m : Finset (L × R)} {p q : List (L × R)}
    (hq : Augmenting g m q)
    (h : ∀ a ∈ p, ∀ b ∈ q, a.1 ≠ b.1 ∧ a.2 ≠ b.2) :
    Augmenting g (flip m p) q := by
  refine ⟨hq.nonempty, hq.simpleLeft, hq.simpleRight, ?_, ?_, ?_, ?_⟩
  · intro b hb
    refine ⟨(hq.add b hb).1, ?_⟩
    intro ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (hq.add b hb).2 (Finset.mem_sdiff.mp ht).1
    · exact (h b (List.mem_toFinset.mp ht) b hb).1 rfl
  · intro b hb
    apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨hq.remove b hb, ?_⟩
    intro ht
    obtain ⟨a, ha, hab⟩ := left_of_removed (List.mem_toFinset.mp ht)
    obtain ⟨c, hc, hcb⟩ := left_of_removed hb
    exact (h a ha c hc).1 (hab.trans hcb.symm)
  · intro a ha e he
    rcases Finset.mem_union.mp he with he | he
    · exact hq.freeStart a ha e (Finset.mem_sdiff.mp he).1
    · have hqmem : a ∈ q := List.mem_of_mem_head? ha
      exact (h e (List.mem_toFinset.mp he) a hqmem).1
  · intro a ha e he
    rcases Finset.mem_union.mp he with he | he
    · exact hq.freeEnd a ha e (Finset.mem_sdiff.mp he).1
    · have hqmem : a ∈ q := List.mem_of_mem_getLast? ha
      exact (h e (List.mem_toFinset.mp he) a hqmem).2

def VertexDisjoint (p q : List (L × R)) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, a.1 ≠ b.1 ∧ a.2 ≠ b.2

theorem batch_correct {g m : Finset (L × R)} (hm : IsMatching m)
    (hmSub : m ⊆ g) (ps : List (List (L × R)))
    (hpaths : ∀ p ∈ ps, Augmenting g m p)
    (hdisjoint : ps.Pairwise VertexDisjoint) :
    let m' := ps.foldl flip m
    m' ⊆ g ∧ IsMatching m' ∧ m'.card = m.card + ps.length := by
  induction ps generalizing m with
  | nil => simpa using And.intro hmSub hm
  | cons p ps ih =>
    have hp := hpaths p List.mem_cons_self
    have hc := List.pairwise_cons.mp hdisjoint
    have hs : flip m p ⊆ g := by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hmSub (Finset.mem_sdiff.mp he).1
      · exact (hp.add e (List.mem_toFinset.mp he)).1
    have next : ∀ q ∈ ps, Augmenting g (flip m p) q :=
      fun q hq => disjoint_paths_preserve (hpaths q (List.mem_cons_of_mem _ hq)) (hc.1 q hq)
    obtain ⟨hg', hm', hn'⟩ := ih (flip_matching hp hm) hs next hc.2
    exact ⟨hg', hm', by simp only [List.foldl_cons, List.length_cons]; rw [hn', flip_card hp]; omega⟩

theorem shortest_sound (edges : List (L × R)) (m : Finset (L × R))
    {p : List (L × R)} (hp : p ∈ shortest edges m) : Augmenting edges.toFinset m p := by
  unfold shortest at hp
  cases he : ((List.range (edges.length + 1)).map fun k =>
    (words edges k).filter (fun p => decide (Augmenting edges.toFinset m p)))
    |>.find? (fun paths => !paths.isEmpty) with
  | none => simp [he] at hp
  | some b =>
    simp only [he, Option.getD_some] at hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem batch_invariant {g m : Finset (L × R)} (todo acc : List (List (L × R)))
    (ha : ∀ p ∈ acc, Augmenting g m p) (ht : ∀ p ∈ todo, Augmenting g m p)
    (hd : acc.Pairwise VertexDisjoint) :
    (∀ p ∈ batch todo acc, Augmenting g m p) ∧ (batch todo acc).Pairwise VertexDisjoint := by
  induction todo generalizing acc with
  | nil => exact ⟨ha, hd⟩
  | cons p ps ih =>
    have ht' : ∀ q ∈ ps, Augmenting g m q := fun q hq => ht q (List.mem_cons_of_mem _ hq)
    unfold batch
    split
    next yes =>
      refine ih (p :: acc) ?_ ht' ?_
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ht q List.mem_cons_self
        · exact ha q hq
      · exact List.pairwise_cons.mpr
          ⟨fun q hq => by
            have hh := List.all_eq_true.mp yes q hq
            unfold compatible at hh
            unfold VertexDisjoint
            exact of_decide_eq_true hh, hd⟩
    next => exact ih acc ha ht' hd

theorem phase_correct (edges : List (L × R)) {m : Finset (L × R)}
    (hm : IsMatching m) (hmSub : m ⊆ edges.toFinset) :
    phase edges m ⊆ edges.toFinset ∧ IsMatching (phase edges m) ∧
    (phase edges m).card = m.card + (batch (shortest edges m) []).length := by
  obtain ⟨hpaths, hdisjoint⟩ := batch_invariant (shortest edges m) []
    (by simp) (fun _ => shortest_sound edges m) (by simp)
  exact batch_correct hm hmSub _ hpaths hdisjoint

end CLRS.MaximumFlow.Hopcroft
