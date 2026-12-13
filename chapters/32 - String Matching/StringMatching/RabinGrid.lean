import StringMatching.RabinMulti

namespace CLRS.StringMatching.RabinKarp.Grid

variable {α R : Type} [CommRing R] [DecidableEq α] [DecidableEq R]
variable (across down : R) (digit : α → R)

/-- An indexed cache entry carries both the hash and a pointer to the row suffix. -/
def getWindow (windowsAtWidth : Array (ℕ × R × List α)) (c : ℕ) : R × List α :=
  match windowsAtWidth[c]? with
  | none => (0,[])
  | some (_,v,suffix) => (v,suffix)

omit [DecidableEq α] [DecidableEq R] in
theorem getWindow_correct {m c : ℕ} (t : List α) (fit : c + m ≤ t.length) :
    getWindow (rowWindows across digit m t).toArray c =
      (hash across digit ((t.drop c).take m),t.drop c) := by
  simp [getWindow,rowWindows_index across digit m t c fit]

/-- Each row is hashed once across, and the column of row hashes is then
hashed down. A hit is reported only after comparing the actual rectangle. -/
def run (n m : ℕ) (p t : List (List α)) : List (ℕ × ℕ) :=
  let cache := t.map (fun row => (rowWindows across digit m row).toArray)
  let want := hash down (hash across digit) p
  (List.range (n+1-m)).flatMap fun c =>
    let column := cache.map (fun h => getWindow h c)
    (rowWindows down Prod.fst p.length column).filterMap fun (r,h,suffix) =>
      if h = want && (suffix.take p.length).map (fun row => row.2.take m) = p
      then some (r,c) else none

def MatchAt (n m : ℕ) (p t : List (List α)) (r c : ℕ) : Prop :=
  r+p.length ≤ t.length ∧ c+m ≤ n ∧
    ((t.drop r).take p.length).map (fun row => (row.drop c).take m) = p

theorem run_correct (n m : ℕ) (p t : List (List α)) (r c : ℕ)
    (rect : ∀ row ∈ t, row.length = n) :
    (r,c) ∈ run across down digit n m p t ↔ MatchAt n m p t r c := by
  let f (c : ℕ) (row : List α) := getWindow (rowWindows across digit m row).toArray c
  have slice (c r : ℕ) (fit : c+m ≤ n) :
      (((t.map (f c)).drop r).take p.length).map (fun row => row.2.take m) =
        ((t.drop r).take p.length).map (fun row => (row.drop c).take m) := by
    simp only [← List.map_drop,← List.map_take,List.map_map]
    apply List.map_congr_left
    intro row hr
    have mem : row ∈ t := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    have hfit : c + m ≤ row.length := by rw [rect row mem]; exact fit
    simp [f,getWindow_correct across digit row hfit]
  have hashes (c r : ℕ) (fit : c+m ≤ n) :
      hash down Prod.fst (((t.map (f c)).drop r).take p.length) =
        hash down (hash across digit) (((t.drop r).take p.length).map (fun row => (row.drop c).take m)) := by
    have mapHash (w : List (R × List α)) :
        hash down Prod.fst w = hash down id (w.map Prod.fst) := by
      simp [hash,List.foldl_map]
    have mapHash' (w : List (List α)) :
        hash down (hash across digit) w = hash down id (w.map (hash across digit)) := by
      simp [hash,List.foldl_map]
    rw [mapHash,mapHash']
    congr 1
    simp only [← List.map_drop,← List.map_take,List.map_map]
    apply List.map_congr_left
    intro row hr
    have mem : row ∈ t := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    have hfit : c + m ≤ row.length := by rw [rect row mem]; exact fit
    simp [f,getWindow_correct across digit row hfit]
  unfold run
  simp only [List.mem_flatMap,List.mem_range,List.mem_filterMap,List.map_map]
  change (∃ j, j < n+1-m ∧
    ∃ q ∈ rowWindows down Prod.fst p.length (t.map (f j)),
      (if q.2.1 = hash down (hash across digit) p &&
         (q.2.2.take p.length).map (fun row => row.2.take m) = p then some (q.1,j) else none) = some (r,c)) ↔ _
  constructor
  · rintro ⟨j,hj,⟨i,h,suffix⟩,hi,ok⟩
    split at ok
    · rename_i e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      obtain ⟨vert,rfl,_⟩ := (rowWindows_spec down Prod.fst p.length (t.map (f j)) i h suffix).mp hi
      have horiz : j+m ≤ n := by omega
      refine ⟨by simpa only [List.length_map] using vert,horiz,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      rw [← slice j i horiz]
      exact e.2
    · contradiction
  · rintro ⟨vert,horiz,e⟩
    let suffix := (t.map (f c)).drop r
    let h := hash down Prod.fst (suffix.take p.length)
    refine ⟨c,by omega,(r,h,suffix),?_,?_⟩
    · exact (rowWindows_spec down Prod.fst p.length (t.map (f c)) r h suffix).mpr
        ⟨by simpa only [List.length_map] using vert,rfl,rfl⟩
    · have eq : h = hash down (hash across digit) p := by
        dsimp only [h,suffix]
        rw [hashes c r horiz,e]
      have box : (suffix.take p.length).map (fun row => row.2.take m) = p :=
        (slice c r horiz).trans e
      simp [eq,box]

end CLRS.StringMatching.RabinKarp.Grid
