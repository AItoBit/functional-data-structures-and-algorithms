import ComputationalGeometry.ClosestPacking

namespace CLRS.ComputationalGeometry.Closest

variable {α : Type}

def followingSeven : List α → List (α × α)
  | [] => []
  | a::as => (as.take 7).map (a,·) ++ followingSeven as

theorem followingSeven_subset {xs : List α} {a b : α} (h : (a,b) ∈ followingSeven xs) :
    (a,b) ∈ pairs xs := by
  induction xs with
  | nil => simp [followingSeven] at h
  | cons x xs ih =>
    rw [followingSeven,List.mem_append] at h
    rcases h with front|tail
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp front
      cases e
      exact mem_pairs_cons.mpr (Or.inl ⟨rfl,List.mem_of_mem_take hy⟩)
    · exact mem_pairs_cons.mpr (Or.inr (ih tail))

theorem following_length {α : Type} (xs : List α) : (followingSeven xs).length ≤ 7*xs.length := by
  induction xs with
  | nil => simp [followingSeven]
  | cons a xs ih =>
    simp only [followingSeven,List.length_append,List.length_map,List.length_take,List.length_cons]
    omega

theorem pair_decomposition {xs : List α} {a b : α} (h : (a,b) ∈ pairs xs) :
    ∃ pre between rest, xs = pre ++ (a :: (between ++ b :: rest)) := by
  induction xs with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    rcases mem_pairs_cons.mp h with ⟨rfl,mem⟩|tail
    · obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      exact ⟨[],l,r,by simp [eq]⟩
    · obtain ⟨l,m,r,eq⟩ := ih tail
      exact ⟨x::l,m,r,by simp [eq]⟩

theorem followingSeven_of_decomposition (a b : α) (pre between rest : List α)
    (bound : between.length+1 ≤ 7) :
    (a,b) ∈ followingSeven (pre ++ (a :: (between ++ b :: rest))) := by
  induction pre with
  | nil =>
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨b,?_,rfl⟩
    have e : (between++b::rest).take (between.length+1) = between++[b] := by
      rw [List.take_append]
      simp
    have sub : List.Sublist ((between++b::rest).take (between.length+1)) ((between++b::rest).take 7) :=
      List.take_sublist_take_left bound
    exact sub.subset (by simp [e])
  | cons x xs ih =>
    exact List.mem_append_right _ ih

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def InStrip (cut d : K) (a : TaggedPoint K) : Prop :=
  leftEdge cut d a.1 ≤ a.2.1 ∧ a.2.1 ≤ leftEdge cut d a.1+d

theorem followingSeven_complete {cut d : K} (hd : 0 < d)
    {xs : List (TaggedPoint K)}
    (sorted : xs.Pairwise (fun a b => a.2.2 ≤ b.2.2))
    (strip : ∀ a ∈ xs, InStrip cut d a)
    (sep : xs.Pairwise (fun a b => a.1=b.1 → d^2 ≤ distanceSq a.2 b.2))
    {a b : TaggedPoint K} (hpair : (a,b) ∈ pairs xs)
    (closer : distanceSq a.2 b.2 < d^2) :
    (a,b) ∈ followingSeven xs := by
  obtain ⟨pre,mid,post,rfl⟩ := pair_decomposition hpair
  apply followingSeven_of_decomposition
  let seg := a :: mid ++ [b]
  have sub : List.Sublist seg (pre ++ (a :: (mid ++ b :: post))) := by
    have h : List.Sublist seg (a :: (mid ++ b :: post)) := by
      apply List.Sublist.cons₂
      exact (List.Sublist.refl mid).append (List.singleton_sublist.mpr (by simp))
    exact h.trans (List.sublist_append_right pre _)
  have ss := sorted.sublist sub
  have sm : (mid++[b]).Pairwise (fun a b : TaggedPoint K => a.2.2≤b.2.2) := ss.of_cons
  have ab : a.2.2 ≤ b.2.2 := (List.pairwise_cons.mp ss).1 b (by simp)
  have vy : (a.2.2-b.2.2)^2 ≤ d^2 := by
    unfold distanceSq at closer
    have n := sq_nonneg (a.2.1-b.2.1)
    linarith
  have abs := sq_le_sq.mp vy
  rw [abs_of_nonpos (sub_nonpos.mpr ab), abs_of_pos hd] at abs
  have upper : b.2.2 ≤ a.2.2+d := by linarith
  have inside (c : TaggedPoint K) (hc : c ∈ [a]++mid++[b]) :
      InBox cut a.2.2 d c := by
    have cs : c ∈ seg := by simpa [seg,List.append_assoc] using hc
    obtain ⟨xl,xu⟩ := strip c (sub.subset cs)
    refine ⟨xl,xu,?_,?_⟩
    · rcases List.mem_cons.mp cs with rfl | tail
      · exact le_rfl
      · exact (List.pairwise_cons.mp ss).1 c tail
    · have hcb : c.2.2 ≤ b.2.2 := by
        rcases List.mem_cons.mp cs with rfl | tail
        · exact ab
        · rcases List.mem_append.mp tail with m | b'
          · exact sm.rel_of_mem_append m (by simp)
          · have e := List.mem_singleton.mp b'
            simpa [e]
      exact hcb.trans upper
  apply seven_between hd a b mid inside
  simpa [seg,List.append_assoc] using sep.sublist sub

end CLRS.ComputationalGeometry.Closest
