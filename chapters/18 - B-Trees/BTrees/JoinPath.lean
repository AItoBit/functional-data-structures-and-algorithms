import BTrees.JoinSplit

namespace CLRS.BTrees.Join

abbrev LeftFrame (α : Type) (h : Nat) := List (Tree α h × α)
abbrev RightFrame (α : Type) (h : Nat) := List (α × Tree α h)

def leftKeys (xs : LeftFrame α h) : List α :=
  xs.flatMap (fun (t,x) => keys t ++ [x])

def rightKeys (xs : RightFrame α h) : List α :=
  xs.flatMap (fun (x,t) => x :: keys t)

/-- Frames on the search path record its unvisited children and the adjacent
separator keys. All children in a single frame have the same height. -/
inductive Path (α : Type) : Nat → Type where
  | found : LeftFrame α h → Tree α h → α → Tree α h → RightFrame α h → Path α (h+1)
  | down : LeftFrame α h → Path α h → RightFrame α h → Path α (h+1)

def pathKeys : Path α h → List α
  | .found ls l x r rs => leftKeys ls ++ keys l ++ [x] ++ keys r ++ rightKeys rs
  | .down ls p rs => leftKeys ls ++ pathKeys p ++ rightKeys rs

def pathKey : Path α h → α
  | .found _ _ x _ _ => x
  | .down _ p _ => pathKey p

abbrev LeftPieces (α : Type) := List (Packed α × α)
abbrev RightPieces (α : Type) := List (α × Packed α)

def leftPieces : Path α h → LeftPieces α × Packed α
  | .found ls l _ _ _ => (ls.map (fun (t,x) => (⟨_,t⟩,x)), ⟨_,l⟩)
  | .down ls p _ => (ls.map (fun (t,x) => (⟨_,t⟩,x)) ++ (leftPieces p).1, (leftPieces p).2)

def rightPieces : Path α h → Packed α × RightPieces α
  | .found _ _ _ r rs => (⟨_,r⟩,rs.map (fun (x,t) => (x,⟨_,t⟩)))
  | .down _ p rs => ((rightPieces p).1,(rightPieces p).2 ++ rs.map (fun (x,t) => (x,⟨_,t⟩)))

def leftPart (p : LeftPieces α × Packed α) : List α :=
  p.1.flatMap (fun (t,x) => packedKeys t ++ [x]) ++ packedKeys p.2

def rightPart (p : Packed α × RightPieces α) : List α :=
  packedKeys p.1 ++ p.2.flatMap (fun (x,t) => x :: packedKeys t)

theorem left_flat (ls : LeftFrame α h) :
    (ls.map (fun (t,x) => ((⟨h,t⟩ : Packed α),x))).flatMap
      (fun (t,x) => packedKeys t ++ [x]) = leftKeys ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨t,x⟩; simp [leftKeys,packedKeys] at ih ⊢; exact ih

theorem right_flat (rs : RightFrame α h) :
    (rs.map (fun (x,t) => (x,(⟨h,t⟩ : Packed α)))).flatMap
      (fun (x,t) => x :: packedKeys t) = rightKeys rs := by
  induction rs with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨x,t⟩; simp [rightKeys,packedKeys] at ih ⊢; exact ih

theorem path_partition (p : Path α h) :
    pathKeys p = leftPart (leftPieces p) ++ [pathKey p] ++ rightPart (rightPieces p) := by
  induction p with
  | found =>
    simp only [pathKeys, pathKey, leftPart, rightPart, leftPieces, rightPieces]
    rw [left_flat, right_flat]
    simp only [packedKeys, List.append_assoc]
  | down l p r ih =>
    rw [pathKeys, ih]
    simp only [pathKey, leftPart, rightPart, leftPieces, rightPieces, List.flatMap_append,
      left_flat, right_flat, List.append_assoc]

def leftHeights (p : Path α h) : List Nat :=
  (leftPieces p).1.map (fun a => a.1.1) ++ [(leftPieces p).2.1]

def rightHeights (p : Path α h) : List Nat :=
  (rightPieces p).1.1 :: (rightPieces p).2.map (fun a => a.2.1)

theorem leftHeights_order (p : Path α h) :
    (leftHeights p).Pairwise (· ≥ ·) ∧ ∀ j ∈ leftHeights p, j < h := by
  induction p with
  | @found h ls l x r rs =>
    have e : leftHeights (Path.found ls l x r rs) = List.replicate (ls.length + 1) h := by
      simp only [leftHeights, leftPieces, List.map_map, Function.comp_def]
      induction ls with
      | nil => rfl
      | cons a as ih => simp [List.replicate_succ, ih, ← List.replicate_succ']
    rw [e]
    constructor
    · exact List.pairwise_replicate.mpr (by simp)
    · intro j hj
      have := List.eq_of_mem_replicate hj
      omega
  | @down h ls p rs ih =>
    have e : leftHeights (Path.down ls p rs) = List.replicate ls.length h ++ leftHeights p := by
      simp only [leftHeights, leftPieces, List.map_append, List.map_map, List.append_assoc]
      congr
      induction ls with
      | nil => rfl
      | cons _ ls ih => simp [Function.comp_def, List.replicate_succ] at ih ⊢
    rw [e]
    refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (by simp), ih.1, ?_⟩, ?_⟩
    · intro a ha b hb
      have := List.eq_of_mem_replicate ha
      have := ih.2 b hb
      omega
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · have := List.eq_of_mem_replicate hj
        omega
      · have := ih.2 j hj
        omega

theorem rightHeights_order (p : Path α h) :
    (rightHeights p).Pairwise (· ≤ ·) ∧ ∀ j ∈ rightHeights p, j < h := by
  induction p with
  | @found h ls l x r rs =>
    have e : rightHeights (Path.found ls l x r rs) = List.replicate (rs.length+1) h := by
      simp only [rightHeights, rightPieces, List.map_map, Function.comp_def, List.replicate_succ]
      congr
      induction rs with
      | nil => rfl
      | cons _ rs ih => simp [List.replicate_succ, ih]
    rw [e]
    constructor
    · exact List.pairwise_replicate.mpr (by simp)
    · intro j hj
      have := List.eq_of_mem_replicate hj
      omega
  | @down h ls p rs ih =>
    have e : rightHeights (Path.down ls p rs) = rightHeights p ++ List.replicate rs.length h := by
      simp only [rightHeights, rightPieces, List.map_append, List.map_map, List.cons_append]
      congr 2
      induction rs with
      | nil => rfl
      | cons _ rs ih => simp [Function.comp_def, List.replicate_succ] at ih ⊢
    rw [e]
    refine ⟨List.pairwise_append.mpr ⟨ih.1, List.pairwise_replicate.mpr (by simp), ?_⟩, ?_⟩
    · intro a ha b hb
      have := List.eq_of_mem_replicate hb
      have := ih.2 a ha
      omega
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · have := ih.2 j hj
        omega
      · have := List.eq_of_mem_replicate hj
        omega

/-- A key of an actual 2–3–4 tree determines an in-order decomposition by
sibling subtrees along one root-to-key path. -/
theorem path_exists (x : α) (t : Tree α h) (hx : x ∈ keys t) :
    ∃ p : Path α h, pathKey p = x ∧ pathKeys p = keys t := by
  induction t with
  | empty => simp [keys] at hx
  | two a y b ia ib =>
    simp only [keys, List.append_assoc] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ha | rfl | hb
    · obtain ⟨p,hp,e⟩ := ia ha
      exact ⟨.down [] p [(y,b)], hp, by simp [pathKeys, leftKeys, rightKeys, e, keys, List.append_assoc]⟩
    · exact ⟨.found [] a x b [], rfl, by simp [pathKeys, leftKeys, rightKeys, keys]⟩
    · obtain ⟨p,hp,e⟩ := ib hb
      exact ⟨.down [(a,y)] p [], hp, by simp [pathKeys, leftKeys, rightKeys,e,keys]⟩
  | three a y b z c ia ib ic =>
    simp only [keys, List.append_assoc] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ha | rfl | hb | rfl | hc
    · obtain ⟨p,hp,e⟩ := ia ha
      exact ⟨.down [] p [(y,b),(z,c)], hp, by simp [pathKeys, leftKeys, rightKeys, e, keys, List.append_assoc]⟩
    · exact ⟨.found [] a x b [(z,c)], rfl, by simp [pathKeys, leftKeys, rightKeys, keys, List.append_assoc]⟩
    · obtain ⟨p,hp,e⟩ := ib hb
      exact ⟨.down [(a,y)] p [(z,c)], hp, by simp [pathKeys,leftKeys,rightKeys,e,keys,List.append_assoc]⟩
    · exact ⟨.found [(a,y)] b x c [], rfl, by simp [pathKeys,leftKeys,rightKeys,keys]⟩
    · obtain ⟨p,hp,e⟩ := ic hc
      exact ⟨.down [(a,y),(b,z)] p [], hp, by simp [pathKeys,leftKeys,rightKeys,e,keys,List.append_assoc]⟩
  | four a y b z c w d ia ib ic id =>
    simp only [keys, List.append_assoc] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ha | rfl | hb | rfl | hc | rfl | hd
    · obtain ⟨p,hp,e⟩ := ia ha
      exact ⟨.down [] p [(y,b),(z,c),(w,d)], hp, by simp [pathKeys,leftKeys,rightKeys,e,keys,List.append_assoc]⟩
    · exact ⟨.found [] a x b [(z,c),(w,d)], rfl, by simp [pathKeys,leftKeys,rightKeys,keys,List.append_assoc]⟩
    · obtain ⟨p,hp,e⟩ := ib hb
      exact ⟨.down [(a,y)] p [(z,c),(w,d)], hp, by simp [pathKeys,leftKeys,rightKeys,e,keys,List.append_assoc]⟩
    · exact ⟨.found [(a,y)] b x c [(w,d)], rfl, by simp [pathKeys,leftKeys,rightKeys,keys,List.append_assoc]⟩
    · obtain ⟨p,hp,e⟩ := ic hc
      exact ⟨.down [(a,y),(b,z)] p [(w,d)], hp, by simp [pathKeys,leftKeys,rightKeys,e,keys,List.append_assoc]⟩
    · exact ⟨.found [(a,y),(b,z)] c x d [], rfl, by simp [pathKeys,leftKeys,rightKeys,keys,List.append_assoc]⟩
    · obtain ⟨p,hp,e⟩ := id hd
      exact ⟨.down [(a,y),(b,z),(c,w)] p [], hp, by simp [pathKeys,leftKeys,rightKeys,e,keys,List.append_assoc]⟩

end CLRS.BTrees.Join
