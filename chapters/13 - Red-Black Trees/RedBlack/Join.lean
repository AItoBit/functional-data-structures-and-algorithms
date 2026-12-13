import RedBlack.Insertion

namespace CLRS.RedBlack.Join

open Insertion

variable {α : Type*}

/-- The index for either child is the parent's inclusive index minus
one when the parent is black. This needs only the current node color. -/
def childIndex (c : Color) (n : ℕ) := if c = .black then n - 1 else n

theorem child_index {c : Color} {l r : Tree α} {x : α} {n : ℕ}
    (h : Balanced (.node c l x r) n) :
    Balanced l (childIndex c n) ∧ Balanced r (childIndex c n) := by
  cases h with
  | red l r _ _ => exact ⟨l,r⟩
  | black l r => exact ⟨l,r⟩

/-- Descend the right spine to the first black node at the target
black-height. The sentinel is a valid site at index zero. The spine
frames are rebuilt using the insertion repairs. -/
def rightAt (short : Tree α) (key : α) (target : ℕ) : Tree α → ℕ → Result α
  | .empty, _ => ⟨.node .red .empty key short, 0, 0⟩
  | .node c l x r, n =>
    if c = .black ∧ n = target then
      ⟨.node .red (.node c l x r) key short, 0, 0⟩
    else
      let z := rightAt short key target r (childIndex c n)
      let (t,d) := if c = .black then repairRight l x z.tree else (.node c l x z.tree,0)
      ⟨t, z.rotations+d, z.visits+1⟩

def leftAt (short : Tree α) (key : α) (target : ℕ) : Tree α → ℕ → Result α
  | .empty, _ => ⟨.node .red short key .empty, 0, 0⟩
  | .node c l x r, n =>
    if c = .black ∧ n = target then
      ⟨.node .red short key (.node c l x r), 0, 0⟩
    else
      let z := leftAt short key target l (childIndex c n)
      let (t,d) := if c = .black then repairLeft z.tree x r else (.node c z.tree x r,0)
      ⟨t, z.rotations+d, z.visits+1⟩

theorem rightAt_inv {short : Tree α} {k : α} {target : ℕ}
    (hs : Balanced short target) (cs : color short = .black) {t : Tree α} {n : ℕ}
    (h : Balanced t n) (le : target ≤ n) : Invariant t n (rightAt short k target t n) := by
  induction h with
  | empty =>
    have eq : target = 0 := by omega
    subst target
    have q : Balanced (.node .red .empty k short) 0 := .red .empty hs rfl cs
    exact ⟨.normal q, fun _ => q, by simp [rightAt], fun _ => q, by simp [rightAt]⟩
  | @red l n r x bl br cl cr ihl ihr =>
    simpa [rightAt, childIndex] using red_right (x:=x) bl cl cr (ihr le)
  | @black l n r x bl br ihl ihr =>
    by_cases same : n+1 = target
    · have h : Balanced (.node .black l x r) target := same ▸ Balanced.black bl br
      have q : Balanced (.node .red (.node .black l x r) k short) (n+1) :=
        same.symm ▸ Balanced.red h hs rfl cs
      simpa [rightAt, same] using
        (show Invariant (.node .black l x r) (n+1) ⟨.node .red (.node .black l x r) k short,0,0⟩
         from ⟨.normal q, fun _ => q, by simp, fun _ => q, by simp⟩)
    · simpa [rightAt, same, childIndex] using
        black_right (x:=x) bl (ihr (by omega))

theorem leftAt_inv {short : Tree α} {k : α} {target : ℕ}
    (hs : Balanced short target) (cs : color short = .black) {t : Tree α} {n : ℕ}
    (h : Balanced t n) (le : target ≤ n) : Invariant t n (leftAt short k target t n) := by
  induction h with
  | empty =>
    have eq : target = 0 := by omega
    subst target
    have q : Balanced (.node .red short k .empty) 0 := .red hs .empty cs rfl
    exact ⟨.normal q, fun _ => q, by simp [leftAt], fun _ => q, by simp [leftAt]⟩
  | @red l n r x bl br cl cr ihl ihr =>
    simpa [leftAt, childIndex] using red_left (x:=x) br cl cr (ihl le)
  | @black l n r x bl br ihl ihr =>
    by_cases same : n+1 = target
    · have h : Balanced (.node .black l x r) target := same ▸ Balanced.black bl br
      have q : Balanced (.node .red short k (.node .black l x r)) (n+1) :=
        same.symm ▸ Balanced.red hs h cs rfl
      simpa [leftAt, same] using
        (show Invariant (.node .black l x r) (n+1) ⟨.node .red short k (.node .black l x r),0,0⟩
         from ⟨.normal q, fun _ => q, by simp, fun _ => q, by simp⟩)
    · simpa [leftAt, same, childIndex] using
        black_left (x:=x) br (ihl (by omega))

theorem rightAt_inorder (short : Tree α) (k : α) (target : ℕ) (t : Tree α) (n : ℕ) :
    inorder (rightAt short k target t n).tree = inorder t ++ k :: inorder short := by
  induction t generalizing n with
  | empty => rfl
  | node c l x r il ir =>
    by_cases stop : c = .black ∧ n = target
    · simp [rightAt, stop, inorder]
    · cases c with
      | red => simp [rightAt, inorder, childIndex, ir, List.append_assoc]
      | black =>
        have different : n ≠ target := fun e => stop ⟨rfl,e⟩
        simp [rightAt, different, inorder, childIndex, ir, inorder_repairRight, List.append_assoc]

theorem leftAt_inorder (short : Tree α) (k : α) (target : ℕ) (t : Tree α) (n : ℕ) :
    inorder (leftAt short k target t n).tree = inorder short ++ k :: inorder t := by
  induction t generalizing n with
  | empty => rfl
  | node c l x r il ir =>
    by_cases stop : c = .black ∧ n = target
    · simp [leftAt, stop, inorder]
    · cases c with
      | red => simp [leftAt, inorder, childIndex, il, List.append_assoc]
      | black =>
        have different : n ≠ target := fun e => stop ⟨rfl,e⟩
        simp [leftAt, different, inorder, childIndex, il, inorder_repairLeft, List.append_assoc]

theorem rightAt_visits (short : Tree α) (k : α) (target : ℕ) (t : Tree α) (n : ℕ) :
    (rightAt short k target t n).visits ≤ height t := by
  induction t generalizing n with
  | empty => simp [rightAt, height]
  | node c l x r il ir =>
    by_cases stop : c = .black ∧ n = target
    · simp [rightAt, stop]
    · simpa only [rightAt, if_neg stop, height] using
        Nat.succ_le_succ ((ir (childIndex c n)).trans (le_max_right (height l) (height r)))

theorem leftAt_visits (short : Tree α) (k : α) (target : ℕ) (t : Tree α) (n : ℕ) :
    (leftAt short k target t n).visits ≤ height t := by
  induction t generalizing n with
  | empty => simp [leftAt, height]
  | node c l x r il ir =>
    by_cases stop : c = .black ∧ n = target
    · simp [leftAt, stop]
    · simpa only [leftAt, if_neg stop, height] using
        Nat.succ_le_succ ((il (childIndex c n)).trans (le_max_left (height l) (height r)))

def splice (l : Tree α) (nl : ℕ) (k : α) (r : Tree α) (nr : ℕ) : Result α :=
  if nr ≤ nl then rightAt r k nr l nl else leftAt l k nl r nr

def join (l : Tree α) (nl : ℕ) (k : α) (r : Tree α) (nr : ℕ) : Tree α :=
  setBlack (splice l nl k r nr).tree

theorem splice_almost {l r : Tree α} {nl nr : ℕ} (k : α)
    (bl : Balanced l nl) (br : Balanced r nr) (cl : color l = .black) (cr : color r = .black) :
    Almost (splice l nl k r nr).tree (max nl nr) := by
  by_cases le : nr ≤ nl
  · rw [splice, if_pos le, max_eq_left le]
    exact (rightAt_inv br cr bl le).almost
  · have le' : nl ≤ nr := by omega
    rw [splice, if_neg le, max_eq_right le']
    exact (leftAt_inv bl cl br le').almost

theorem inorder_join (l : Tree α) (nl : ℕ) (k : α) (r : Tree α) (nr : ℕ) :
    inorder (join l nl k r nr) = inorder l ++ k :: inorder r := by
  rw [join, inorder_setBlack, splice]
  split
  · apply rightAt_inorder
  · apply leftAt_inorder

theorem join_valid [LinearOrder α] {l r : Tree α} {nl nr : ℕ} (k : α)
    (bl : Balanced l nl) (br : Balanced r nr) (hl : Valid l) (hr : Valid r)
    (lk : ∀ a ∈ inorder l, a < k) (kr : ∀ b ∈ inorder r, k < b) :
    Valid (join l nl k r nr) := by
  refine ⟨?_, paint _, finish (splice_almost k bl br hl.2.1 hr.2.1)⟩
  rw [inorder_join]
  refine List.pairwise_append.mpr ⟨hl.1, List.pairwise_cons.mpr ⟨kr,hr.1⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact lk a ha
  · exact (lk a ha).trans (kr b hb)

/-- The non-strict separator version stated in the chapter. The
combined inorder sequence retains all records, including equal-key records. -/
theorem join_nondecreasing [LinearOrder α] {l r : Tree α} {nl nr : ℕ} (k : α)
    (bl : Balanced l nl) (br : Balanced r nr) (cl : color l = .black) (cr : color r = .black)
    (hl : (inorder l).Pairwise (· ≤ ·)) (hr : (inorder r).Pairwise (· ≤ ·))
    (lk : ∀ a ∈ inorder l, a ≤ k) (kr : ∀ b ∈ inorder r, k ≤ b) :
    (inorder (join l nl k r nr)).Pairwise (· ≤ ·) ∧
      color (join l nl k r nr) = .black ∧ ∃ n, Balanced (join l nl k r nr) n := by
  refine ⟨?_, paint _, finish (splice_almost k bl br cl cr)⟩
  rw [inorder_join]
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨kr,hr⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact lk a ha
  · exact (lk a ha).trans (kr b hb)

theorem visit_bound [LinearOrder α] {l r : Tree α} {nl nr : ℕ} (k : α)
    (hl : Valid l) (hr : Valid r) :
    (splice l nl k r nr).visits ≤ 2 * Nat.log 2 (size l + size r + 1) := by
  have ll : size l+1 ≤ size l+size r+1 := by omega
  have lr : size r+1 ≤ size l+size r+1 := by omega
  unfold splice
  split
  · exact (rightAt_visits ..).trans ((height_bound hl).trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right ll)))
  · exact (leftAt_visits ..).trans ((height_bound hr).trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right lr)))

theorem rotations_bound {l r : Tree α} {nl nr : ℕ} (k : α)
    (bl : Balanced l nl) (br : Balanced r nr) (cl : color l = .black) (cr : color r = .black) :
    (splice l nl k r nr).rotations ≤ 2 := by
  unfold splice
  split
  · rename_i h
    exact (rightAt_inv br cr bl h).at_most_two
  · rename_i h
    exact (leftAt_inv bl cl br (by omega)).at_most_two

/-- The caller needs only the stored index, plus the color of the
new root before it is blackened, to maintain the cached attribute. -/
def afterBlackening (n : ℕ) (t : Tree α) := if color t = .red then n+1 else n

theorem blacken_index {t : Tree α} {n : ℕ} (h : Almost t n) :
    Balanced (setBlack t) (afterBlackening n t) := by
  cases h with
  | normal h =>
    cases h with
    | empty => exact .empty
    | red hl hr _ _ => exact .black hl hr
    | black hl hr => exact .black hl hr
  | left hl hr _ => exact .black hl hr
  | right hl _ hr => exact .black hl hr

theorem insert_cached_index [LT α] [DecidableLT α] (k : α) {t : Tree α} {n : ℕ} (h : Balanced t n) :
    Balanced (insert k t) (afterBlackening n (raw k t).tree) :=
  blacken_index (raw_almost k h)

end CLRS.RedBlack.Join
