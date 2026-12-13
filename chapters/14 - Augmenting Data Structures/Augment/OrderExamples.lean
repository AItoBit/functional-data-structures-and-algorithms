import Augment.OrderCursor
import Augment.Insert
import Augment.Erase
import RedBlack.FixedSizeRatios

namespace CLRS.Augment.OrderStatistics

open CLRS.RedBlack (Color)
variable {α : Type*}

private def b (l : OTree ℕ) (x : ℕ) (r : OTree ℕ) := mk sizeSpec .black l x r
private def r (l : OTree ℕ) (x : ℕ) (s : OTree ℕ) := mk sizeSpec .red l x s

/-- Figure 14.1 retains both occurrences of keys 14 and 21. -/
def figure : OTree ℕ :=
  b (r (b (r (b (r .empty 3 .empty) 7 .empty) 10 (b .empty 12 .empty)) 14
        (b (r .empty 14 .empty) 16 .empty)) 17
        (b (b .empty 19 (r .empty 20 .empty)) 21 (b .empty 21 .empty))) 26
    (b (r (b .empty 28 .empty) 30 (b (r .empty 35 .empty) 38 (r .empty 39 .empty)))
      41 (b .empty 47 .empty))

theorem figure_sound : Sound figure := by
  unfold figure b r
  simp [Consistent]

theorem figure_balanced : CLRS.RedBlack.Balanced (forget figure) 3 := by
  unfold figure b r
  simp only [forget_mk, forget]
  repeat first
    | exact CLRS.RedBlack.Balanced.empty
    | apply CLRS.RedBlack.Balanced.black
    | apply CLRS.RedBlack.Balanced.red
    | rfl

theorem figure_contents :
    contents figure = [3,7,10,12,14,14,16,17,19,20,21,21,26,28,30,35,38,39,41,47] := by
  decide

/-- Each row gives the current node's key, requested one-based rank, and
the local one-based rank of that node. -/
def selectTrace : OTree α → ℕ → List (α × ℕ × ℕ)
  | .empty, _ => []
  | .node _ l x r _, i =>
    let k := cachedSize l + 1
    (x, i, k) ::
      if i = k then [] else if i < k then selectTrace l i else selectTrace r (i-k)

theorem exercise_14_1_1 :
    selectTrace figure 10 = [(26,10,13),(17,10,8),(21,2,3),(19,2,1),(20,1,1)] ∧
      osSelect figure 10 = (some 20,5) := by
  decide

def traceUp : List (Parent α) → ℕ → List (α × ℕ)
  | [], _ => []
  | p :: ps, i =>
    let j := skipped p + i
    (parentKey p,j) :: traceUp ps j

def rankTrace (c : Cursor α) : List (α × ℕ) :=
  match c.focus with
  | .empty => []
  | .node _ l x _ _ =>
    let i := cachedSize l + 1
    (x,i) :: traceUp c.ancestors i

theorem exercise_14_1_2 :
    (focusAt figure 15 []).map rankTrace =
      some [(35,1),(38,1),(30,3),(41,3),(26,16)] ∧
    (focusAt figure 15 []).map (fun c => c.osRank) = some (16,5) := by
  decide

theorem figure_rank_38 :
    (focusAt figure 16 []).map rankTrace =
      some [(38,2),(30,4),(41,4),(26,17)] := by
  decide

theorem duplicate_handles :
    (focusAt figure 4 []).map (fun c => color c.focus) = some .black ∧
    (focusAt figure 5 []).map (fun c => color c.focus) = some .red := by
  decide

theorem iterative_example : selectLoop 5 figure 9 0 = (some 20,5) := by
  decide

/-- The order-statistic cache satisfies the invariant after cached insertion. -/
theorem insert_order [LinearOrder α] (k : α) (t : OTree α) (hc : Sound t)
    (ht : CLRS.RedBlack.Valid (forget t)) (fresh : k ∉ contents t) :
    Sound (insert sizeSpec k t) ∧ CLRS.RedBlack.Valid (forget (insert sizeSpec k t)) ∧
    (contents (insert sizeSpec k t)).Perm (k :: contents t) := by
  obtain ⟨ok, eq⟩ := insert_refines sizeSpec k t hc
  refine ⟨ok, ?_, ?_⟩
  · rw [eq]
    exact CLRS.RedBlack.Insertion.insert_valid k (forget t) ht fresh
  · unfold contents
    rw [eq]
    exact CLRS.RedBlack.Insertion.insert_perm k (forget t)

/-- Cached deletion agrees with removing the matching key from the inorder list. -/
theorem erase_order [LinearOrder α] (k : α) (t : OTree α) (hc : Sound t)
    (ht : CLRS.RedBlack.Valid (forget t)) :
    Sound (erase sizeSpec k t) ∧ CLRS.RedBlack.Valid (forget (erase sizeSpec k t)) ∧
    contents (erase sizeSpec k t) = (contents t).erase k := by
  obtain ⟨ok, eq⟩ := erase_refines sizeSpec k t hc
  refine ⟨ok, ?_, ?_⟩
  · rw [eq]
    exact CLRS.RedBlack.Delete.erase_valid k ht
  · unfold contents
    rw [eq]
    exact CLRS.RedBlack.Delete.erase_keys k (forget t) ht.1

theorem select_logarithmic [LT α] (t : OTree α) (i : ℕ) (hc : Sound t)
    (ht : CLRS.RedBlack.Valid (forget t)) :
    (select t i).2 ≤ 2 * Nat.log 2 (cachedSize t + 1) :=
  (select_cost t i).trans (depth_logarithmic t hc ht)

theorem successor_logarithmic [LinearOrder α] (k : α) (offset : ℕ) (t : OTree α)
    (hc : Sound t) (ht : CLRS.RedBlack.Valid (forget t)) :
    (successorAt k offset t).2 ≤ 4 * Nat.log 2 (cachedSize t + 1) := by
  have a := successorAt_cost k offset t
  have e := depth_logarithmic t hc ht
  omega

/-- Use a single root-cache read as the fuel bound. Early return keeps the
number of executed iterations bounded by height. -/
def osSelectIter (t : OTree α) (i : ℕ) : Option α × ℕ :=
  if i = 0 then (none,0) else selectLoop (cachedSize t) t (i-1) 0

theorem osSelectIter_eq (t : OTree α) (hc : Sound t) (i : ℕ) :
    osSelectIter t i = osSelect t i := by
  have enough : depth t ≤ cachedSize t := by
    rw [size_length t hc, CLRS.RedBlack.size_inorder]
    exact CLRS.RedBlack.height_le_size _
  by_cases z : i = 0
  · simp [osSelectIter, osSelect, z]
  · simp [osSelectIter, osSelect, z, selectLoop_spec _ _ _ _ enough]

theorem osSelectIter_cost (t : OTree α) (hc : Sound t) (i : ℕ) :
    (osSelectIter t i).2 ≤ depth t := by
  rw [osSelectIter_eq t hc i]
  exact osSelect_cost t i

/-- The public key-rank query uses one-based indexing. -/
def osKeyRank [LinearOrder α] (k : α) (t : OTree α) : Option ℕ × ℕ :=
  let out := keyRank k t
  (out.1.map (·+1), out.2)

theorem osKeyRank_spec [LinearOrder α] (k : α) (t : OTree α) (hc : Sound t)
    (ord : (contents t).Pairwise (· < ·)) (i : ℕ) :
    (osKeyRank k t).1 = some (i+1) ↔ (contents t)[i]? = some k := by
  rw [← keyRank_select k t hc ord i]
  simp [osKeyRank, Option.map_eq_some_iff]

end CLRS.Augment.OrderStatistics
