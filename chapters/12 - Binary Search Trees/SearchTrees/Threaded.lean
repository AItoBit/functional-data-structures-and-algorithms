import SearchTrees.Update

namespace CLRS.SearchTrees.Threaded

variable {α : Type*} [LinearOrder α]

/-- A distinct key is its node's address. The record stores child and
successor links. Payloads, if any, can be stored in a separate map. -/
structure Cell (α : Type*) where
  left : Option α := none
  right : Option α := none
  successor : Option α := none
  deriving Repr

structure Store (α : Type*) where
  root : Option α
  cell : α → Cell α

structure Position (α : Type*) where
  found : Option α
  parent : Option α
  lower : Option α
  upper : Option α
  visits : ℕ
  deriving Repr

/-- Root search also recovers the parent and the two bounding ancestors.
The budget may be any upper bound on the number of nodes on a branch. -/
def locate (S : Store α) (key : α) : ℕ → Option α → Option α → Option α → Option α → Position α
  | 0, _, p, lo, hi => ⟨none,p,lo,hi,0⟩
  | _+1, none, p, lo, hi => ⟨none,p,lo,hi,0⟩
  | n+1, some x, p, lo, hi =>
    if key = x then ⟨some x,p,lo,hi,1⟩
    else
      let q := if key < x then locate S key n (S.cell x).left (some x) lo (some x)
        else locate S key n (S.cell x).right (some x) (some x) hi
      {q with visits := q.visits+1}

def search (S : Store α) (budget : ℕ) (key : α) :=
  locate S key budget S.root none none none

theorem locate_bound (S : Store α) (k : α) (n : ℕ) (x p lo hi : Option α) :
    (locate S k n x p lo hi).visits ≤ n := by
  induction n generalizing x p lo hi with
  | zero => rfl
  | succ n ih =>
    cases x with
    | none => simp [locate]
    | some x =>
      unfold locate
      split
      · simp
      · split
        · exact Nat.succ_le_succ (ih _ _ _ _)
        · exact Nat.succ_le_succ (ih _ _ _ _)

def Encodes (S : Store α) (start : Option α) : Tree α → Prop
  | .empty => start = none
  | .node l x r =>
    start = some x ∧ Encodes S (S.cell x).left l ∧ Encodes S (S.cell x).right r

/-- Structural specification of the descent, including all ancestors kept by
the executable pointer search. -/
def trace (key : α) (p lo hi : Option α) : Tree α → Position α
  | .empty => ⟨none,p,lo,hi,0⟩
  | .node l x r =>
    if key = x then ⟨some x,p,lo,hi,1⟩
    else
      let q := if key < x then trace key (some x) lo (some x) l
        else trace key (some x) (some x) hi r
      {q with visits := q.visits+1}

theorem locate_equiv (S : Store α) (k : α) (t : Tree α) (start p lo hi : Option α)
    (enc : Encodes S start t) (budget : ℕ) (enough : height t ≤ budget) :
    locate S k budget start p lo hi = trace k p lo hi t := by
  induction t generalizing start p lo hi budget with
  | empty => cases budget <;> simp_all [Encodes, locate, trace]
  | node l x r il ir =>
    obtain ⟨rfl, el, er⟩ := enc
    cases budget with
    | zero => simp [height] at enough
    | succ budget =>
      have hl : height l ≤ budget := by simp [height] at enough; omega
      have hr : height r ≤ budget := by simp [height] at enough; omega
      by_cases he : k = x
      · simp [locate, trace, he]
      · by_cases h : k < x
        · simp [locate, trace, he, h, il _ _ _ _ el _ hl]
        · simp [locate, trace, he, h, ir _ _ _ _ er _ hr]

theorem trace_found (k : α) (t : Tree α) (valid : Valid t) (p lo hi : Option α) :
    (trace k p lo hi t).found = some k ↔ k ∈ inorder t := by
  induction t generalizing p lo hi with
  | empty => simp [trace, inorder]
  | node l x r il ir =>
    obtain ⟨vl, vr, hl, hr⟩ := (valid_node l x r).mp valid
    by_cases he : k = x
    · subst k; simp [trace, inorder]
    · have h := Update.moveSearch k l x r valid
      by_cases hk : k < x
      · simp only [trace, he, if_false, if_pos hk, il vl, inorder, List.mem_append,
          List.mem_cons, false_or]
        exact ⟨Or.inl, fun hm => (h (by simpa [inorder, he] using hm) he).1 hk⟩
      · simp only [trace, he, if_false, hk, ir vr, inorder, List.mem_append,
          List.mem_cons, false_or]
        exact ⟨Or.inr, fun hm => (h (by simpa [inorder, he] using hm) he).2 hk⟩

theorem search_correct (S : Store α) (k : α) (t : Tree α) (valid : Valid t)
    (enc : Encodes S S.root t) (budget : ℕ) (enough : height t ≤ budget) :
    (search S budget k).found = some k ↔ k ∈ inorder t := by
  rw [search, locate_equiv S k t S.root none none none enc budget enough]
  exact trace_found k t valid none none none

def write (S : Store α) (i : α) (c : Cell α) : Store α :=
  {S with cell := Function.update S.cell i c}

def setSucc (S : Store α) (pre succ : Option α) : Store α :=
  pre.elim S (fun p => write S p {(S.cell p) with successor := succ})

/-- Replace a supplied child or the root; the parent is recovered by search. -/
def transplant (S : Store α) (p : Option α) (old : α) (new : Option α) : Store α :=
  match p with
  | none => {S with root := new}
  | some x =>
    let c := S.cell x
    if c.left = some old then write S x {c with left := new}
    else write S x {c with right := new}

def insert (S : Store α) (budget : ℕ) (x : α) : Store α × ℕ :=
  let q := search S budget x
  match q.found with
  | some _ => (S,q.visits)
  | none =>
    let R := match q.parent with
      | none => {S with root := some x}
      | some p =>
        let c := S.cell p
        if x < p then write S p {c with left := some x}
        else write S p {c with right := some x}
    (write (setSucc R q.lower (some x)) x ⟨none,none,q.upper⟩,q.visits)

def rightmost (S : Store α) : ℕ → α → α × ℕ
  | 0, x => (x,0)
  | n+1, x =>
    match (S.cell x).right with
    | none => (x,1)
    | some r =>
      let q := rightmost S n r
      (q.1,q.2+1)

omit [LinearOrder α] in
theorem rightmost_bound (S : Store α) (n : ℕ) (x : α) : (rightmost S n x).2 ≤ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold rightmost
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

/-- The predecessor's thread is bypassed before transplanting the successor.
A successor already adjacent to the deleted node keeps its right child. -/
def delete (S : Store α) (budget : ℕ) (x : α) : Store α × ℕ :=
  let q := search S budget x
  match q.found with
  | none => (S,q.visits)
  | some _ =>
    let c := S.cell x
    let pred := match c.left with
      | none => (q.lower,0)
      | some l => let m := rightmost S budget l; (some m.1,m.2)
    let R := setSucc S pred.1 c.successor
    let work := q.visits + pred.2
    match c.left, c.right with
    | none, r => (transplant R q.parent x r,work)
    | l, none => (transplant R q.parent x l,work)
    | some _, some _ =>
      match c.successor with
      | none => (S,work)
      | some y =>
        let yPos := search S budget y
        let lifted := if yPos.parent = some x then R
          else transplant R yPos.parent y (S.cell y).right
        let shifted := transplant lifted q.parent x (some y)
        let cy := shifted.cell y
        let cy' := if yPos.parent = some x then {cy with left := c.left}
          else {cy with left := c.left, right := c.right}
        (write shifted y cy', work + yPos.visits)

theorem insert_budget (S : Store α) (budget : ℕ) (x : α) :
    (insert S budget x).2 ≤ budget := by
  have b : (search S budget x).visits ≤ budget := locate_bound S x budget S.root none none none
  cases h : (search S budget x).found <;> simpa only [insert, h] using b

theorem delete_budget (S : Store α) (budget : ℕ) (x : α) :
    (delete S budget x).2 ≤ 3 * budget := by
  have b : (search S budget x).visits ≤ budget := locate_bound S x budget S.root none none none
  cases h : (search S budget x).found with
  | none => simp only [delete, h]; omega
  | some z =>
    cases l : (S.cell x).left with
    | none => simp only [delete, h, l]; omega
    | some a =>
      have p := rightmost_bound S budget a
      cases r : (S.cell x).right with
      | none => simp only [delete, h, l, r]; omega
      | some c =>
        cases s : (S.cell x).successor with
        | none => simp only [delete, h, l, r, s]; omega
        | some y =>
          have q : (search S budget y).visits ≤ budget :=
            locate_bound S y budget S.root none none none
          simp only [delete, h, l, r, s]
          omega

end CLRS.SearchTrees.Threaded
