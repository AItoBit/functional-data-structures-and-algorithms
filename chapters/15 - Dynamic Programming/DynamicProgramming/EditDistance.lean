import DynamicProgramming.Bellman

namespace CLRS.DynamicProgramming.EditDistance

open Bellman

inductive Op (α : Type*) where
  | copy | replace (new : α) | delete | insert (new : α) | twiddle | kill
  deriving Repr, DecidableEq

structure Prices where
  copy : ℤ
  replace : ℤ
  delete : ℤ
  insert : ℤ
  twiddle : Option ℤ
  kill : Option ℤ

/-- All characters of both strings are consumed. Kill is terminal. Prices
are signed so the same model can minimize a negated alignment score. -/
inductive Edit (c : Prices) : List α → List α → Answer (Op α) → Prop
  | done : Edit c [] [] ⟨0, []⟩
  | kill {xs w} : c.kill = some w → Edit c xs [] ⟨w, [.kill]⟩
  | copy {a xs ys r} : Edit c xs ys r → Edit c (a::xs) (a::ys) (prepend c.copy .copy r)
  | replace {a b xs ys r} : a ≠ b → Edit c xs ys r →
      Edit c (a::xs) (b::ys) (prepend c.replace (.replace b) r)
  | delete {a xs ys r} : Edit c xs ys r → Edit c (a::xs) ys (prepend c.delete .delete r)
  | insert {b xs ys r} : Edit c xs ys r → Edit c xs (b::ys) (prepend c.insert (.insert b) r)
  | twiddle {a b xs ys r w} : c.twiddle = some w → Edit c xs ys r →
      Edit c (a::b::xs) (b::a::ys) (prepend w .twiddle r)

structure Move (α : Type*) where
  read : ℕ
  write : ℕ
  cost : ℤ
  label : Op α
  deriving Repr

def deletion (c : Prices) (a : Option α) : List (Move α) :=
  if a.isSome then [⟨1,0,c.delete,.delete⟩] else []

def insertion (c : Prices) (b : Option α) : List (Move α) :=
  b.toList.map fun y => ⟨0,1,c.insert,.insert y⟩

def replaceCopy [DecidableEq α] (c : Prices) (a b : Option α) : List (Move α) :=
  match a, b with
  | some x, some y =>
    if x = y then [⟨1,1,c.copy,.copy⟩] else [⟨1,1,c.replace,.replace y⟩]
  | _, _ => []

def exchange [DecidableEq α] (c : Prices) (a b u v : Option α) : List (Move α) :=
  match a, b, u, v with
  | some x, some y, some p, some q =>
    if x = q ∧ y = p then c.twiddle.toList.map (fun w => ⟨2,2,w,.twiddle⟩) else []
  | _, _, _, _ => []

def moves [DecidableEq α] (c : Prices) (a b u v : Option α) : List (Move α) :=
  deletion c a ++ insertion c u ++ replaceCopy c a u ++ exchange c a b u v

theorem deletion_sound (c : Prices) (xs ys : List α) {d : Move α}
    (h : d ∈ deletion c xs[0]?) (rest : Edit c (xs.drop d.read) (ys.drop d.write) p) :
    Edit c xs ys (prepend d.cost d.label p) := by
  cases xs with
  | nil => simp [deletion] at h
  | cons a xs =>
    simp [deletion] at h
    subst d
    exact .delete rest

theorem insertion_sound (c : Prices) (xs ys : List α) {d : Move α}
    (h : d ∈ insertion c ys[0]?) (rest : Edit c (xs.drop d.read) (ys.drop d.write) p) :
    Edit c xs ys (prepend d.cost d.label p) := by
  cases ys with
  | nil => simp [insertion] at h
  | cons a ys =>
    simp [insertion] at h
    subst d
    exact .insert rest

theorem replaceCopy_sound [DecidableEq α] (c : Prices) (xs ys : List α) {d : Move α}
    (h : d ∈ replaceCopy c xs[0]? ys[0]?)
    (rest : Edit c (xs.drop d.read) (ys.drop d.write) p) :
    Edit c xs ys (prepend d.cost d.label p) := by
  cases xs with
  | nil => cases ys <;> simp [replaceCopy] at h
  | cons a xs =>
    cases ys with
    | nil => simp [replaceCopy] at h
    | cons b ys =>
      by_cases eq : a = b
      · subst b
        simp [replaceCopy] at h
        subst d
        exact .copy rest
      · simp [replaceCopy,eq] at h
        subst d
        exact .replace eq rest

theorem exchange_sound [DecidableEq α] (c : Prices) (xs ys : List α) {d : Move α}
    (h : d ∈ exchange c xs[0]? xs[1]? ys[0]? ys[1]?)
    (rest : Edit c (xs.drop d.read) (ys.drop d.write) p) :
    Edit c xs ys (prepend d.cost d.label p) := by
  match xs, ys with
  | a::b::xs, u::v::ys =>
    by_cases eq : a = v ∧ b = u
    · obtain ⟨rfl,rfl⟩ := eq
      cases he : c.twiddle with
      | none => simp [exchange,he] at h
      | some w =>
        simp [exchange,he] at h
        subst d
        exact .twiddle he rest
    · simp [exchange,eq] at h
  | [], [] | [], [_] | [], _::_::_ | [_], [] | [_], [_] | [_], _::_::_ |
    _::_::_, [] | _::_::_, [_] => simp [exchange] at h

theorem moves_sound [DecidableEq α] (c : Prices) (xs ys : List α) {d : Move α}
    (h : d ∈ moves c xs[0]? xs[1]? ys[0]? ys[1]?)
    (rest : Edit c (xs.drop d.read) (ys.drop d.write) p) :
    Edit c xs ys (prepend d.cost d.label p) := by
  simp only [moves,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact deletion_sound c xs ys h rest
  · exact insertion_sound c xs ys h rest
  · exact replaceCopy_sound c xs ys h rest
  · exact exchange_sound c xs ys h rest

theorem moves_bound [DecidableEq α] (c : Prices) (a b u v : Option α) :
    (moves c a b u v).length ≤ 4 := by
  have h₁ : (deletion c a).length ≤ 1 := by cases a <;> simp [deletion]
  have h₂ : (insertion c u).length ≤ 1 := by cases u <;> simp [insertion]
  have h₃ : (replaceCopy c a u).length ≤ 1 := by
    cases a <;> cases u <;> simp [replaceCopy]; split <;> simp
  have h₄ : (exchange c a b u v).length ≤ 1 := by
    cases a <;> cases b <;> cases u <;> cases v <;> simp [exchange]
    cases c.twiddle <;> simp; split <;> simp
  simp only [moves,List.length_append]
  omega

def pack (n i j : ℕ) := i * (n+1) + j

theorem pack_div {n i j : ℕ} (hj : j ≤ n) : pack n i j / (n+1) = i := by
  unfold pack
  rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < n+1), Nat.div_eq_of_lt (by omega : j < n+1)]
  simp

theorem pack_mod {n i j : ℕ} (hj : j ≤ n) : pack n i j % (n+1) = j := by
  simp [pack,Nat.add_mod,Nat.mod_eq_of_lt (show j < n+1 by omega)]

theorem pack_unpack (n k : ℕ) : pack n (k / (n+1)) (k % (n+1)) = k := by
  simpa [pack,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div k (n+1)

theorem pack_step {n i j r w : ℕ} (hj : j ≤ n) (hr : r ≤ i) (hw : w ≤ j)
    (pos : 0 < r+w) : pack n (i-r) (j-w) < pack n i j := by
  unfold pack
  by_cases zr : r = 0
  · subst r
    simp only [Nat.sub_zero]
    omega
  · have hi : i-r+1 ≤ i := by omega
    have hm := Nat.mul_le_mul_right (n+1) hi
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega

/-- A suffix is represented in constant time by its remaining count. -/
def suffix (a : Array α) (remaining : ℕ) := a.toList.drop (a.size-remaining)

theorem suffix_length (a : Array α) (r : ℕ) (h : r ≤ a.size) :
    (suffix a r).length = r := by
  simp [suffix,Array.length_toList]
  omega

theorem suffix_drop (a : Array α) (r used : ℕ) (h : r ≤ a.size) (hu : used ≤ r) :
    (suffix a r).drop used = suffix a (r-used) := by
  simp only [suffix,List.drop_drop]
  congr 1
  omega

theorem suffix_full (a : Array α) : suffix a a.size = a.toList := by simp [suffix]

def symbol (a : Array α) (remaining k : ℕ) : Option α :=
  a[a.size-remaining+k]?

theorem symbol_suffix (a : Array α) (remaining k : ℕ) :
    symbol a remaining k = (suffix a remaining)[k]? := by
  simp [symbol,suffix,List.getElem?_drop]

def terminals (c : Prices) (i j : ℕ) : List (Edge (Op α)) :=
  if j = 0 then (if i=0 then [.stop 0] else []) ++
    c.kill.toList.map (fun w => .stop w (some .kill)) else []

def edges [DecidableEq α] (c : Prices) (x y : Array α) (i j : ℕ) : List (Edge (Op α)) :=
  terminals c i j ++
    (moves c (symbol x i 0) (symbol x i 1) (symbol y j 0) (symbol y j 1)).filterMap
      (fun d => if d.read ≤ i ∧ d.write ≤ j ∧ 0 < d.read + d.write then
        some (.step (pack y.size (i-d.read) (j-d.write)) d.cost d.label) else none)

def graph [DecidableEq α] (c : Prices) (x y : Array α) : Graph (Op α) :=
  fun k => edges c x y (k/(y.size+1)) (k%(y.size+1))

theorem graph_at [DecidableEq α] (c : Prices) (x y : Array α) (i j : ℕ) (h : j ≤ y.size) :
    graph c x y (pack y.size i j) = edges c x y i j := by
  simp only [graph,pack_div h,pack_mod h]

theorem terminals_step (c : Prices) (i j : ℕ) (k : ℕ) (w : ℤ) (op : Op α) :
    Edge.step k w op ∉ terminals c i j := by
  by_cases hj : j=0 <;> by_cases hi : i=0 <;> cases hk : c.kill <;> simp [terminals,hj,hi,hk]

theorem graph_descending [DecidableEq α] (c : Prices) (x y : Array α) : Descending (graph c x y) := by
  intro k j w a he
  rw [graph,edges,List.mem_append] at he
  rcases he with he|he
  · exact (terminals_step c _ _ j w a he).elim
  · obtain ⟨d,hd,hs⟩ := List.mem_filterMap.mp he
    split at hs
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := by simpa using hs
      have jlt : k%(y.size+1) ≤ y.size := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      exact (pack_step jlt h.1 h.2.1 h.2.2).trans_le (pack_unpack y.size k).le
    · contradiction


theorem suffix_empty (a : Array α) : suffix a 0 = [] := by
  apply List.length_eq_zero_iff.mp
  exact suffix_length a 0 (Nat.zero_le _)

theorem suffix_cons {a : Array α} {i : ℕ} {u : α} {us : List α}
    (hi : i ≤ a.size) (hx : u :: us = suffix a i) :
    1 ≤ i ∧ us = suffix a (i-1) := by
  have he := congrArg List.length hx
  rw [suffix_length a i hi] at he
  have h : 1 ≤ i := by simp at he; omega
  exact ⟨h,by rw [← suffix_drop a i 1 hi h, ← hx]; rfl⟩

theorem suffix_two {a : Array α} {i : ℕ} {u v : α} {us : List α}
    (hi : i ≤ a.size) (hx : u :: v :: us = suffix a i) :
    2 ≤ i ∧ us = suffix a (i-2) := by
  have he := congrArg List.length hx
  rw [suffix_length a i hi] at he
  have h : 2 ≤ i := by simp at he; omega
  exact ⟨h,by rw [← suffix_drop a i 2 hi h, ← hx]; rfl⟩

theorem stop_sound (c : Prices) (x y : Array α) (i j : ℕ) {w a}
    (h : Edge.stop w a ∈ terminals c i j) :
    Edit c (suffix x i) (suffix y j) ⟨w,a.toList⟩ := by
  by_cases hj : j = 0
  · subst j
    rw [suffix_empty]
    by_cases hi : i = 0 <;> cases hk : c.kill <;> simp [terminals,hi,hk] at h
    · obtain ⟨rfl,rfl⟩ := h
      rw [hi,suffix_empty]
      exact .done
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [hi,suffix_empty]
        exact .done
      · exact .kill hk
    · obtain ⟨rfl,rfl⟩ := h
      exact .kill hk
  · simp [terminals,hj] at h


theorem plan_sound [DecidableEq α] (c : Prices) (x y : Array α) {k p}
    (h : Plan (graph c x y) k p) :
    ∀ i j, i ≤ x.size → j ≤ y.size → k = pack y.size i j →
      Edit c (suffix x i) (suffix y j) p := by
  induction h with
  | stop he =>
    intro i j hi hj eq
    rw [eq, graph_at _ _ _ _ _ hj, edges, List.mem_append] at he
    rcases he with he|he
    · exact stop_sound c x y i j he
    · obtain ⟨e,he,hs⟩ := List.mem_filterMap.mp he
      split at hs <;> simp at hs
  | step he hp ih =>
    intro i j hi hj eq
    rw [eq, graph_at _ _ _ _ _ hj, edges, List.mem_append] at he
    rcases he with he|he
    · exact (terminals_step c i j _ _ _ he).elim
    · obtain ⟨d,hd,hs⟩ := List.mem_filterMap.mp he
      split at hs
      · rename_i h
        obtain ⟨rfl,rfl,rfl⟩ := by simpa using hs
        simp only [symbol_suffix] at hd
        apply moves_sound c _ _ hd
        rw [suffix_drop x i d.read hi h.1, suffix_drop y j d.write hj h.2.1]
        exact ih _ _ (by omega) (by omega) rfl
      · contradiction

theorem add_move [DecidableEq α] (c : Prices) (x y : Array α) (i j : ℕ)
    (hj : j ≤ y.size) (d : Move α)
    (hm : d ∈ moves c (symbol x i 0) (symbol x i 1) (symbol y j 0) (symbol y j 1))
    (bounds : d.read ≤ i ∧ d.write ≤ j ∧ 0 < d.read+d.write)
    (hp : Plan (graph c x y) (pack y.size (i-d.read) (j-d.write)) p) :
    Plan (graph c x y) (pack y.size i j) (prepend d.cost d.label p) := by
  apply Plan.step _ hp
  rw [graph_at _ _ _ _ _ hj,edges,List.mem_append]
  exact Or.inr (List.mem_filterMap.mpr ⟨d,hm,by simp [bounds]⟩)

theorem plan_complete [DecidableEq α] (c : Prices) (x y : Array α) {xs ys p}
    (e : Edit c xs ys p) :
    ∀ i j, i ≤ x.size → j ≤ y.size → xs = suffix x i → ys = suffix y j →
      Plan (graph c x y) (pack y.size i j) p := by
  induction e with
  | done =>
    intro i j hi hj hx hy
    have xi := congrArg List.length hx
    have yj := congrArg List.length hy
    rw [suffix_length x i hi] at xi
    rw [suffix_length y j hj] at yj
    subst i
    subst j
    apply Plan.stop (a := none)
    change Edge.stop 0 none ∈ graph c x y (pack y.size 0 0)
    rw [graph_at _ _ _ _ _ (Nat.zero_le _),edges,List.mem_append]
    exact Or.inl (by simp [terminals])
  | kill hkill =>
    intro i j hi hj hx hy
    have yj := congrArg List.length hy
    rw [suffix_length y j hj] at yj
    subst j
    apply Plan.stop (a := some (Op.kill : Op α))
    change Edge.stop _ (some Op.kill) ∈ graph c x y (pack y.size i 0)
    rw [graph_at _ _ _ _ _ (Nat.zero_le _),edges,List.mem_append]
    exact Or.inl (by simp [terminals,hkill])
  | copy e ih =>
    intro i j hi hj hx hy
    obtain ⟨ip,xs⟩ := suffix_cons hi hx
    obtain ⟨jp,ys⟩ := suffix_cons hj hy
    refine add_move c x y i j hj ⟨1,1,c.copy,.copy⟩ ?_ ⟨ip,jp,Nat.zero_lt_succ _⟩
      (ih _ _ (by omega) (by omega) xs ys)
    simp [symbol_suffix, ← hx, ← hy,moves,replaceCopy]
  | replace ne e ih =>
    intro i j hi hj hx hy
    obtain ⟨ip,xs⟩ := suffix_cons hi hx
    obtain ⟨jp,ys⟩ := suffix_cons hj hy
    refine add_move c x y i j hj ⟨1,1,c.replace,.replace _⟩ ?_ ⟨ip,jp,Nat.zero_lt_succ _⟩
      (ih _ _ (by omega) (by omega) xs ys)
    simp [symbol_suffix, ← hx, ← hy,moves,replaceCopy,ne]
  | delete e ih =>
    intro i j hi hj hx hy
    obtain ⟨ip,xs⟩ := suffix_cons hi hx
    refine add_move c x y i j hj ⟨1,0,c.delete,.delete⟩ ?_ ⟨ip,Nat.zero_le _,Nat.zero_lt_succ _⟩
      (ih _ _ (by omega) (by omega) xs (by simpa using hy))
    simp [symbol_suffix, ← hx,moves,deletion]
  | insert e ih =>
    intro i j hi hj hx hy
    obtain ⟨jp,ys⟩ := suffix_cons hj hy
    refine add_move c x y i j hj ⟨0,1,c.insert,.insert _⟩ ?_ ⟨Nat.zero_le _,jp,Nat.zero_lt_succ _⟩
      (ih _ _ (by omega) (by omega) (by simpa using hx) ys)
    simp [symbol_suffix, ← hy,moves,insertion]
  | twiddle htw e ih =>
    intro i j hi hj hx hy
    obtain ⟨ip,xs⟩ := suffix_two hi hx
    obtain ⟨jp,ys⟩ := suffix_two hj hy
    refine add_move c x y i j hj ⟨2,2,_,.twiddle⟩ ?_ ⟨ip,jp,Nat.zero_lt_succ _⟩
      (ih _ _ (by omega) (by omega) xs ys)
    simp [symbol_suffix, ← hx, ← hy,moves,exchange,htw]

def distance [DecidableEq α] (c : Prices) (x y : Array α) : Option (Answer (Op α)) :=
  solve (graph c x y) (pack y.size x.size y.size)

theorem distance_correct [DecidableEq α] (c : Prices) (x y : Array α) :
    Best (Edit c x.toList y.toList) (distance c x y) := by
  have h := solve_best (graph c x y) (graph_descending c x y) (pack y.size x.size y.size)
  constructor
  · intro p hp
    simpa [suffix_full] using plan_sound c x y (h.1 p hp) _ _ (le_refl _) (le_refl _) rfl
  · intro p hp
    exact h.2 p (plan_complete c x y hp _ _ (le_refl _) (le_refl _) (suffix_full x).symm (suffix_full y).symm)

theorem graph_width [DecidableEq α] (c : Prices) (x y : Array α) (i : ℕ) :
    (graph c x y i).length ≤ 6 := by
  have hs (r s : ℕ) : (terminals c r s : List (Edge (Op α))).length ≤ 2 := by
    by_cases hr : r=0 <;> by_cases hs : s=0 <;> cases h : c.kill <;> simp [terminals,hr,hs,h]
  rw [graph,edges,List.length_append]
  have h₁ := hs (i/(y.size+1)) (i%(y.size+1))
  change _ ≤ 2+4
  apply Nat.add_le_add h₁
  exact (List.length_filterMap_le _ _).trans (moves_bound c
    (symbol x (i/(y.size+1)) 0) (symbol x (i/(y.size+1)) 1)
    (symbol y (i%(y.size+1)) 0) (symbol y (i%(y.size+1)) 1))

/-- Replay the source consumption and emitted characters independently of
the dynamic-programming table. -/
def replay : List (Op α) → List α → Option (List α)
  | [], [] => some []
  | [.kill], _ => some []
  | .copy::ops, a::xs => (replay ops xs).map (a :: ·)
  | .replace b::ops, _::xs => (replay ops xs).map (b :: ·)
  | .delete::ops, _::xs => replay ops xs
  | .insert b::ops, xs => (replay ops xs).map (b :: ·)
  | .twiddle::ops, a::b::xs => (replay ops xs).map (b :: a :: ·)
  | _, _ => none

theorem replay_correct {c : Prices} {xs ys : List α} {p : Answer (Op α)}
    (h : Edit c xs ys p) : replay p.script xs = some ys := by
  induction h <;> simp [prepend,replay, *]

def scriptCost (c : Prices) : Op α → ℤ
  | .copy => c.copy
  | .replace _ => c.replace
  | .delete => c.delete
  | .insert _ => c.insert
  | .twiddle => c.twiddle.getD 0
  | .kill => c.kill.getD 0

theorem scriptCost_correct {c : Prices} {xs ys : List α} {p : Answer (Op α)}
    (h : Edit c xs ys p) : (p.script.map (scriptCost c)).sum = p.cost := by
  induction h <;> simp [prepend,scriptCost, *]

theorem script_length {c : Prices} {xs ys : List α} {p : Answer (Op α)}
    (h : Edit c xs ys p) : p.script.length ≤ xs.length + ys.length + 1 := by
  induction h <;> simp [prepend] at * <;> omega

theorem num_cells (m n : ℕ) : pack n m n + 1 = (m+1)*(n+1) := by
  rw [pack,Nat.add_mul,Nat.one_mul]
  omega

theorem distance_cells [DecidableEq α] (c : Prices) (x y : Array α) :
    (table (graph c x y) (pack y.size x.size y.size+1)).size =
      (x.size+1)*(y.size+1) := by rw [table_size,num_cells]

theorem work_bound [DecidableEq α] (c : Prices) (x y : Array α) :
    fillCharge (graph c x y) (pack y.size x.size y.size+1) ≤ (x.size+1)*(y.size+1)*7 := by
  rw [← num_cells]
  exact fillCharge_le _ _ 6 fun i _ => graph_width c x y i

def textbookScript : List (Op Char) :=
  [.copy,.copy,.replace 't',.delete,.copy,.insert 'u',.insert 'i',.insert 's',.twiddle,.insert 'c',.kill]

theorem textbook_edit_replay : replay textbookScript "algorithm".toList = some "altruistic".toList :=
  by decide

end CLRS.DynamicProgramming.EditDistance
