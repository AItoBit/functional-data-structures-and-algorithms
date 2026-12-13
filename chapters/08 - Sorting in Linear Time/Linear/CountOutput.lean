import Linear.CountExamples

/-! # The recorded countdown writes implement stable counting sort -/
namespace CLRS.Linear.Count
variable {α : Type*} {k : ℕ}

def bucket (key : α → Fin k) (xs : List α) (i : Fin k) :=
  xs.filter fun x => decide (key x = i)

theorem bucket_prefix_length (key : α → Fin k) (xs : List α) (i : Fin k) :
    (((List.finRange k).take i.val).flatMap (bucket key xs)).length = starts key xs i := by
  rw [starts,prefix_spec _ _ i.isLt.le,List.length_flatMap]
  unfold bucket
  rw [bucket_sum key _ _ ((List.take_sublist _ _).nodup (List.nodup_finRange k))]
  simp only [in_rank_prefix]

theorem bucket_output (key : α → Fin k) (xs : List α) (i : Fin k) {j : ℕ}
    (hj : j < (bucket key xs i).length) :
    (sort key xs)[starts key xs i + j]? = (bucket key xs i)[j]? := by
  let prefixKeys := (List.finRange k).take i.val
  let suffixKeys := (List.finRange k).drop (i.val+1)
  have e : List.finRange k = prefixKeys ++ i :: suffixKeys := by
    change List.finRange k = (List.finRange k).take i.val ++ i :: (List.finRange k).drop (i.val+1)
    have h : i.val < (List.finRange k).length := by simp
    have H := List.take_append_drop i.val (List.finRange k)
    rw [List.drop_eq_getElem_cons h] at H
    simpa using H.symm
  have E := bucket_prefix_length key xs i
  have S : sort key xs = prefixKeys.flatMap (bucket key xs) ++
      (bucket key xs i ++ suffixKeys.flatMap (bucket key xs)) := by
    unfold sort
    simp only [gather_eq]
    nth_rw 1 [e]
    rw [List.flatMap_append,List.flatMap_cons]; rfl
  have hL : (prefixKeys.flatMap (bucket key xs)).length = starts key xs i := E
  rw [S,List.getElem?_append_right (by rw [hL]; omega),hL]
  rw [Nat.add_sub_cancel_left,List.getElem?_append_left hj]

theorem positions_correct (key : α → Fin k) (xs : List α) (p : ℕ × α)
    (hp : p ∈ positions key xs) : (sort key xs)[p.1]? = some p.2 := by
  let i := key p.2
  have H := subtrace key (starts key xs) (initEnds key xs) xs.reverse
    (reverse_counts _ _ _ _ (start_counts key xs)) i
  have M : p ∈ (writes key (initEnds key xs) xs.reverse).filter (fun t => decide (key t.2 = i)) :=
    List.mem_filter.mpr ⟨hp,by simp [i]⟩
  rw [H] at M
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp M
  obtain ⟨x,j⟩ := z
  have hj : j < (bucket key xs i).length := by
    have b := List.snd_lt_of_mem_zipIdx hz
    simpa [bucket,List.filter_reverse] using b
  have h : (bucket key xs i).reverse[j]? = some x := by
    simpa [bucket,List.filter_reverse] using List.mk_mem_zipIdx_iff_getElem?.mp hz
  have PL : (xs.reverse.filter fun x => decide (key x = i)).length = (bucket key xs i).length := by
    simp [bucket,List.filter_reverse]
  rw [← eq,PL]
  simp only
  have NE : starts key xs i + (bucket key xs i).length - 1 - j =
      starts key xs i + ((bucket key xs i).length-1-j) := by omega
  rw [NE,bucket_output _ _ _ (by omega)]
  simpa only [List.getElem?_reverse hj,Nat.sub_sub] using h

/-- All output positions are assigned. This also establishes that
the countdown trace fully specifies the sorted vector. -/
theorem positions_complete (key : α → Fin k) (xs : List α) (j : ℕ) {x : α}
    (hx : (sort key xs)[j]? = some x) :
    (j,x) ∈ positions key xs := by
  let i := key x
  have mem : x ∈ sort key xs := List.mem_iff_getElem?.mpr ⟨j,hx⟩
  have es : sort key xs = (List.finRange k).flatMap (bucket key xs) := by
    simp only [sort,bucket,gather_eq]
    rfl
  have hi : i.val < (List.finRange k).length := by simp
  have decom : List.finRange k =
      (List.finRange k).take i.val ++ i :: (List.finRange k).drop (i.val+1) := by
    have H := List.take_append_drop i.val (List.finRange k)
    rw [List.drop_eq_getElem_cons hi] at H
    simpa using H.symm
  let L := ((List.finRange k).take i.val).flatMap (bucket key xs)
  let R := ((List.finRange k).drop (i.val+1)).flatMap (bucket key xs)
  have E : sort key xs = L ++ bucket key xs i ++ R := by
    rw [es]
    nth_rw 1 [decom]
    simp [L,R,List.append_assoc]
  have outL : x ∉ L := by
    intro h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    have ax : key x = a := of_decide_eq_true (List.mem_filter.mp hm).2
    have tt := (in_rank_prefix a i.val).mp ha
    change i = a at ax
    rw [← ax] at tt
    omega
  have outR : x ∉ R := by
    intro h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    have ax : key x = a := of_decide_eq_true (List.mem_filter.mp hm).2
    obtain ⟨m,hm,em⟩ := List.mem_drop_iff_getElem.mp ha
    have hval := congrArg Fin.val em
    have G : i.val+1+m = a.val := by simpa using hval
    change i = a at ax
    rw [← ax] at G
    omega
  have fst : L.length ≤ j := by
    by_cases h : L.length ≤ j
    · exact h
    · have hJ : j < L.length := by omega
      rw [E, List.append_assoc, List.getElem?_append_left hJ] at hx
      exact (outL (List.mem_iff_getElem?.mpr ⟨j,hx⟩)).elim
  have snd : j < L.length+(bucket key xs i).length := by
    by_cases h : j < L.length+(bucket key xs i).length
    · exact h
    · rw [E, List.getElem?_append_right (show (L ++ bucket key xs i).length ≤ j by simp; omega)] at hx
      exact (outR (List.mem_iff_getElem?.mpr ⟨_,hx⟩)).elim
  let u := j-L.length
  have hu : u < (bucket key xs i).length := by unfold u; omega
  have hu' : (bucket key xs i)[u]? = some x := by
    rw [E,List.append_assoc,List.getElem?_append_right fst,List.getElem?_append_left hu] at hx
    exact hx
  let v := (bucket key xs i).length-1-u
  have hv : v < (bucket key xs i).length := by unfold v; omega
  have hv' : (bucket key xs i).reverse[v]? = some x := by
    rw [List.getElem?_reverse' (show v+u+1 = (bucket key xs i).length by unfold v; omega)]
    exact hu'
  have Z : (x,v) ∈ (xs.reverse.filter (fun x => decide (key x = i))).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa [bucket,List.filter_reverse] using hv')
  have H := subtrace key (starts key xs) (initEnds key xs) xs.reverse
    (reverse_counts _ _ _ _ (start_counts key xs)) i
  apply List.mem_of_mem_filter (p:=fun p => decide (key p.2 = i))
  rw [positions,H]
  refine List.mem_map.mpr ⟨(x,v),Z,?_⟩
  have El : L.length = starts key xs i := bucket_prefix_length key xs i
  have PL : (xs.reverse.filter fun x => decide (key x = i)).length = (bucket key xs i).length := by
    simp [bucket,List.filter_reverse]
  rw [PL,← El]
  congr 1
  dsimp only [v,u,Prod.snd]
  omega


theorem ends_reverse (key : α → Fin k) (xs : List α) :
    initEnds key xs.reverse = initEnds key xs := by
  apply Vector.ext
  intro j hj
  simp only [initEnds,Vector.getElem_ofFn]
  rw [prefix_spec key xs.reverse (by omega),prefix_spec key xs (by omega)]
  simp [List.filter_reverse]

theorem forward_positions (key : α → Fin k) (xs : List α) :
    forwardPositions key xs = positions key xs.reverse := by
  simp [forwardPositions,positions,ends_reverse]

theorem forward_positions_correct (key : α → Fin k) (xs : List α) (p : ℕ × α)
    (hp : p ∈ forwardPositions key xs) : (forwardSort key xs)[p.1]? = some p.2 := by
  rw [forward_positions] at hp
  exact positions_correct key xs.reverse p hp

theorem forward_positions_complete (key : α → Fin k) (xs : List α) (j : ℕ) {x : α}
    (hx : (forwardSort key xs)[j]? = some x) :
    (j,x) ∈ forwardPositions key xs := by
  rw [forward_positions]
  exact positions_complete key xs.reverse j hx

end CLRS.Linear.Count
