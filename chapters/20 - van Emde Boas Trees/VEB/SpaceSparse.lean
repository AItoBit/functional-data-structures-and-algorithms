import VEB.Cost

namespace CLRS.VEB.Space.Sparse

open Cost (lower upper Trace)

inductive Tree where
  | vacant
  | node (min max : ℕ) (summary : Tree) (clusters : List (ℕ × Tree))
  deriving Inhabited, Repr

def empty : Tree := .vacant

def singleton (x : ℕ) : Tree := .node x x .vacant []

def minimum : Tree → Option ℕ
  | .vacant => none
  | .node m _ _ _ => some m

def maximum : Tree → Option ℕ
  | .vacant => none
  | .node _ m _ _ => some m

def find (i : ℕ) : List (ℕ × Tree) → Tree
  | [] => .vacant
  | (j,t)::cs => if i = j then t else find i cs

def set (i : ℕ) (t : Tree) : List (ℕ × Tree) → List (ℕ × Tree)
  | [] => [(i,t)]
  | (j,s)::cs => if i = j then (i,t)::cs else (j,s)::set i t cs

mutual
  def nodes : Tree → ℕ
    | .vacant => 0
    | .node _ _ s cs => 1 + nodes s + childNodes cs
  termination_by t => sizeOf t
  decreasing_by all_goals simp_wf; omega

  def childNodes : List (ℕ × Tree) → ℕ
    | [] => 0
    | (_,t)::ts => nodes t + childNodes ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

theorem set_nodes (i : ℕ) (t : Tree) (cs : List (ℕ × Tree)) :
    childNodes (set i t cs) + nodes (find i cs) = childNodes cs + nodes t := by
  induction cs with
  | nil => simp [set,find,nodes,childNodes]
  | cons p cs ih =>
    obtain ⟨j,s⟩ := p
    by_cases h : i = j
    · simp [set,find,h,childNodes]; omega
    · simp [set,find,h,childNodes]; omega

/-- Count recursive levels, charging an immediate singleton cluster
installation to the current level. The dictionary is an association-list
reference model. A dynamic hash table implements the same interface. -/
def insertCount (bits x : ℕ) : Tree → Tree × ℕ
  | .vacant => (singleton x,1)
  | .node m M summary clusters =>
    if _h : 1 < bits then
      let fresh := max x m
      let low := fresh % 2 ^ lower bits
      let high := fresh / 2 ^ lower bits
      match find high clusters with
      | .vacant =>
        let out := insertCount (upper bits) high summary
        (.node (min x m) (max x M) out.1 (set high (singleton low) clusters), out.2+1)
      | .node lo hi ss cs =>
        let out := insertCount (lower bits) low (.node lo hi ss cs)
        (.node (min x m) (max x M) summary (set high out.1 clusters), out.2+1)
    else (.node (min x m) (max x M) summary clusters,1)
termination_by _ => bits
decreasing_by
  · exact Cost.upper_lt _h
  · exact lt_of_le_of_lt (Cost.lower_le_upper bits) (Cost.upper_lt _h)

def insert (bits x : ℕ) (t : Tree) : Tree := (insertCount bits x t).1

def nextCount (bits x : ℕ) : Tree → Option ℕ × ℕ
  | .vacant => (none,1)
  | .node m M summary clusters =>
    if x < m then (some m,1)
    else if M ≤ x then (none,1)
    else if _h : 1 < bits then
      let scale := 2 ^ lower bits
      let high := x / scale
      let low := x % scale
      let candidate := find high clusters
      if (maximum candidate).any (low < ·) then
        let out := nextCount (lower bits) low candidate
        (out.1.map (high*scale + ·),out.2+1)
      else
        let out := nextCount (upper bits) high summary
        (out.1.bind fun i => (minimum (find i clusters)).map (i*scale + ·),out.2+1)
    else (some M,1)
termination_by _ => bits
decreasing_by
  · exact lt_of_le_of_lt (Cost.lower_le_upper bits) (Cost.upper_lt _h)
  · exact Cost.upper_lt _h

def successor (bits x : ℕ) (t : Tree) : Option ℕ := (nextCount bits x t).1

theorem empty_space : nodes empty = 0 := by simp [empty,nodes]

def createWork : ℕ := 1

theorem singleton_space (x : ℕ) : nodes (singleton x) = 1 := by
  simp [singleton,nodes,childNodes]

theorem insert_trace (bits x : ℕ) (t : Tree) :
    Trace bits (insertCount bits x t).2 := by
  induction bits using Nat.strong_induction_on generalizing x t with
  | h bits ih =>
    cases t with
    | vacant => simpa [insertCount] using Trace.immediate bits
    | node m M s cs =>
      by_cases h : 1 < bits
      · rw [insertCount,dif_pos h]
        dsimp only
        split
        · exact Trace.recur _ _ _ h (le_refl _) (ih _ (Cost.upper_lt h) _ _)
        · exact Trace.recur _ _ _ h (Cost.lower_le_upper _)
            (ih _ (lt_of_le_of_lt (Cost.lower_le_upper _) (Cost.upper_lt h)) _ _)
      · simpa [insertCount,h] using Trace.immediate bits

theorem next_trace (bits x : ℕ) (t : Tree) :
    Trace bits (nextCount bits x t).2 := by
  induction bits using Nat.strong_induction_on generalizing x t with
  | h bits ih =>
    cases t with
    | vacant => simpa [nextCount] using Trace.immediate bits
    | node m M s cs =>
      by_cases xm : x < m
      · simpa [nextCount,xm] using Trace.immediate bits
      by_cases mx : M ≤ x
      · simpa [nextCount,xm,mx] using Trace.immediate bits
      by_cases d : 1 < bits
      · rw [nextCount,if_neg xm,if_neg mx,dif_pos d]
        dsimp only
        split
        · exact Trace.recur _ _ _ d (Cost.lower_le_upper _)
            (ih _ (lt_of_le_of_lt (Cost.lower_le_upper _) (Cost.upper_lt d)) _ _)
        · exact Trace.recur _ _ _ d (le_refl _) (ih _ (Cost.upper_lt d) _ _)
      · simpa [nextCount,xm,mx,d] using Trace.immediate bits

theorem insert_space (bits x : ℕ) (t : Tree) :
    nodes (insert bits x t) ≤ nodes t + (insertCount bits x t).2 := by
  induction bits using Nat.strong_induction_on generalizing x t with
  | h bits ih =>
    cases t with
    | vacant => simp [insert,insertCount,singleton_space,nodes]
    | node m M s cs =>
      by_cases h : 1 < bits
      · unfold insert
        rw [insertCount,dif_pos h]
        dsimp only
        generalize hh : max x m / 2 ^ lower bits = hi
        generalize hl : max x m % 2 ^ lower bits = lo
        cases e : find hi cs with
        | vacant =>
          have ac := ih _ (Cost.upper_lt h) hi s
          have se := set_nodes hi (singleton lo) cs
          rw [e,nodes,singleton_space] at se
          simp only [Nat.add_zero] at se
          simp only [nodes,Prod.fst,Prod.snd,se]
          change nodes (insertCount (upper bits) hi s).1 ≤ _ at ac
          omega
        | node cm cM cS cC =>
          have ac := ih _ (lt_of_le_of_lt (Cost.lower_le_upper _) (Cost.upper_lt h))
            lo (.node cm cM cS cC)
          change nodes (insertCount (lower bits) lo (.node cm cM cS cC)).1 ≤ _ at ac
          have se := set_nodes hi (insertCount (lower bits) lo (.node cm cM cS cC)).1 cs
          rw [e,nodes] at se
          rw [nodes] at ac
          simp only [nodes,Prod.fst,Prod.snd]
          omega
      · simp [insert,insertCount,h,nodes]

def load (bits : ℕ) (t : Tree) (xs : List ℕ) : Tree :=
  xs.foldl (fun t x => insert bits x t) t

theorem load_space (bits : ℕ) (t : Tree) (xs : List ℕ) :
    nodes (load bits t xs) ≤ nodes t + xs.length * (Nat.clog 2 bits+1) := by
  induction xs generalizing t with
  | nil => simp [load]
  | cons x xs ih =>
    have a := insert_space bits x t
    have b := Cost.trace_bits (insert_trace bits x t)
    have c := ih (insert bits x t)
    simp only [load,List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at c ⊢
    omega

end CLRS.VEB.Space.Sparse
