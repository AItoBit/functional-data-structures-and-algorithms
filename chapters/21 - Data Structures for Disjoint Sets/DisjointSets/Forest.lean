import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic

namespace CLRS.DisjointSets.Forest

/-- A fixed address space. A slot in the initial state represents a singleton
created by MAKE-SET. Functional fields are executable persistent maps. -/
structure State (n : ℕ) where
  parent : Fin n → Fin n
  rank : Fin n → ℕ
  cap : ℕ

def make (n : ℕ) : State n := ⟨id, fun _ => 0, 0⟩

def State.Valid (s : State n) : Prop :=
  (∀ x, s.rank x ≤ s.cap) ∧
  ∀ x, s.parent x ≠ x → s.rank x < s.rank (s.parent x)

theorem make_valid (n : ℕ) : (make n).Valid := by
  constructor
  · intro x; rfl
  · intro x h; exact (h rfl).elim

/-- The nonterminal vertices of a path, in the order they are visited. -/
inductive Walk (p : Fin n → Fin n) : Fin n → Fin n → List (Fin n) → Prop
  | root : p x = x → Walk p x x []
  | step : p x ≠ x → Walk p (p x) r xs → Walk p x r (x :: xs)

def Reach (p : Fin n → Fin n) (x r : Fin n) : Prop := ∃ xs, Walk p x r xs

theorem Walk.root_eq {p : Fin n → Fin n} {x r : Fin n} {xs : List (Fin n)}
    (h : Walk p x r xs) : p r = r := by
  induction h with
  | root h => exact h
  | step _ _ ih => exact ih

theorem Walk.unique {p : Fin n → Fin n} {x r q : Fin n} {xs ys : List (Fin n)}
    (a : Walk p x r xs) (b : Walk p x q ys) : r = q := by
  induction a generalizing q ys with
  | root e => cases b with
    | root _ => rfl
    | step ne _ => exact (ne e).elim
  | step ne _ ih =>
    cases b with
    | root e => exact (ne e).elim
    | step _ hb => exact ih hb

theorem Walk.member {p : Fin n → Fin n} {x r y : Fin n} {xs : List (Fin n)}
    (h : Walk p x r xs) (hy : y ∈ xs) : Reach p y r := by
  induction h with
  | root => simp at hy
  | @step x r xs ne walk ih =>
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨_, .step ne walk⟩
    · exact ih hm

theorem Walk.member_not_root {p : Fin n → Fin n} {x r y : Fin n} {xs : List (Fin n)}
    (h : Walk p x r xs) (hy : y ∈ xs) : p y ≠ y := by
  induction h with
  | root => simp at hy
  | step ne _ ih =>
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ne
    · exact ih hm

theorem Walk.rank_le {s : State n} {x r : Fin n} {xs : List (Fin n)}
    (h : Walk s.parent x r xs) (valid : s.Valid) : s.rank x + xs.length ≤ s.rank r := by
  induction h with
  | root => simp
  | @step x r xs ne _ ih =>
    have inc := valid.2 x ne
    simp only [List.length_cons]
    omega

/-- A two-pass find. The first pass collects the path, the second writes the
new root to exactly the visited non-root nodes. -/
def follow (p : Fin n → Fin n) : ℕ → Fin n → Option (Fin n × List (Fin n))
  | 0, _ => none
  | fuel+1, x =>
    if p x = x then some (x, [])
    else (follow p fuel (p x)).map fun (r, xs) => (r, x :: xs)

theorem follow_sound {p : Fin n → Fin n} {fuel : ℕ} {x r : Fin n} {xs : List (Fin n)}
    (h : follow p fuel x = some (r, xs)) : Walk p x r xs := by
  induction fuel generalizing x r xs with
  | zero => simp [follow] at h
  | succ fuel ih =>
    by_cases root : p x = x
    · simp [follow, root] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .root root
    · cases e : follow p fuel (p x) with
      | none => simp [follow, root, e] at h
      | some o =>
        obtain ⟨q,ys⟩ := o
        simp [follow, root, e] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .step root (ih e)

theorem follow_total {s : State n} (hs : s.Valid) (x : Fin n) (fuel : ℕ)
    (h : s.cap < s.rank x + fuel) :
    ∃ r xs, follow s.parent fuel x = some (r,xs) := by
  induction fuel generalizing x with
  | zero =>
    have := hs.1 x
    omega
  | succ fuel ih =>
    by_cases e : s.parent x = x
    · exact ⟨x, [], by simp [follow,e]⟩
    · have lt := hs.2 x e
      obtain ⟨r,xs,hx⟩ := ih (s.parent x) (by omega)
      exact ⟨r,x::xs,by simp [follow,e,hx]⟩

def compress (s : State n) (r : Fin n) (path : List (Fin n)) : State n :=
  {s with parent := fun x => if x ∈ path then r else s.parent x}

theorem compress_valid {s : State n} {x r : Fin n} {path : List (Fin n)}
    (hs : s.Valid) (walk : Walk s.parent x r path) :
    (compress s r path).Valid := by
  refine ⟨hs.1, ?_⟩
  intro y ne
  by_cases hm : y ∈ path
  · have hy := walk.member_not_root hm
    obtain ⟨ys, wy⟩ := walk.member hm
    have le := wy.rank_le hs
    have le' := hs.2 y hy
    cases wy with
    | root e => exact (hy e).elim
    | step _ _ =>
      simp only [List.length_cons] at le
      simp [compress, hm]
      omega
  · simpa [compress,hm] using hs.2 y (by simpa [compress,hm] using ne)

theorem compress_reach {s : State n} {x r y q : Fin n}
    {path ys : List (Fin n)} (a : Walk s.parent x r path) (b : Walk s.parent y q ys) :
    Reach (compress s r path).parent y q := by
  have nr : r ∉ path := fun h => a.member_not_root h a.root_eq
  induction b with
  | @root y e =>
    have hy : y ∉ path := fun h => a.member_not_root h e
    exact ⟨[], .root (by simp [compress,hy,e])⟩
  | @step y q ys ne b ih =>
    by_cases hy : y ∈ path
    · obtain ⟨ls,w⟩ := a.member hy
      have eq := w.unique (.step ne b)
      subst q
      have yr : y ≠ r := fun e => nr (e ▸ hy)
      refine ⟨[y], .step (by simpa [compress,hy] using Ne.symm yr) ?_⟩
      have er : (compress s r path).parent r = r := by simp [compress,nr,a.root_eq]
      have ep : (compress s r path).parent y = r := by simp [compress,hy]
      rw [ep]
      exact .root er
    · have ep : (compress s r path).parent y = s.parent y := by simp [compress,hy]
      obtain ⟨ls,w⟩ := ih
      exact ⟨y::ls, .step (ep ▸ ne) (ep.symm ▸ w)⟩

def State.find (s : State n) (x : Fin n) : Option (State n × Fin n × ℕ) :=
  (follow s.parent (s.cap+1) x).map fun (r,path) => (compress s r path,r,path.length+1)

theorem find_total (s : State n) (h : s.Valid) (x : Fin n) :
    ∃ s' r c, s.find x = some (s',r,c) := by
  obtain ⟨r,xs,e⟩ := follow_total h x (s.cap+1) (by omega)
  exact ⟨compress s r xs,r,xs.length+1,by simp [State.find,e]⟩

theorem find_spec {s s' : State n} {x r : Fin n} {c : ℕ}
    (hs : s.Valid) (h : s.find x = some (s',r,c)) :
    s'.Valid ∧ Reach s.parent x r ∧ c ≤ s.cap+1 ∧ s'.rank = s.rank ∧
      ∀ y q, Reach s'.parent y q ↔ Reach s.parent y q := by
  cases e : follow s.parent (s.cap+1) x with
  | none => simp [State.find,e] at h
  | some out =>
    obtain ⟨root,path⟩ := out
    simp [State.find,e] at h
    obtain ⟨es,er,ec⟩ := h
    subst s'
    subst r
    subst c
    have w := follow_sound e
    have b := w.rank_le hs
    have ba := hs.1 root
    refine ⟨compress_valid hs w,⟨_,w⟩,by omega,rfl,?_⟩
    intro y q
    constructor
    · rintro ⟨ys,hy⟩
      obtain ⟨q', zs, hz⟩ := follow_total hs y (s.cap+1) (by omega)
      have hz := follow_sound hz
      obtain ⟨ts,w'⟩ := compress_reach w hz
      rw [hy.unique w']
      exact ⟨zs,hz⟩
    · rintro ⟨ts,wt⟩
      exact compress_reach w wt


/-- Attach root `a` under root `b`, optionally incrementing the winner
when both roots have the same rank. -/
def linkTo (s : State n) (a b : Fin n) (bump : Bool) : State n :=
  ⟨fun x => if x = a then b else s.parent x,
    fun x => s.rank x + if x = b ∧ bump = true then 1 else 0,
    s.cap + if bump then 1 else 0⟩

theorem linkTo_valid {s : State n} {a b : Fin n} {bump : Bool} (hs : s.Valid)
    (hb : s.parent b = b) (lt : s.rank a < (linkTo s a b bump).rank b) :
    (linkTo s a b bump).Valid := by
  constructor
  · intro x
    have le := hs.1 x
    cases bump <;> by_cases xb : x = b <;> simp [linkTo,xb] at * <;> omega
  · intro x ne
    by_cases xa : x = a
    · subst x
      have ab : a ≠ b := by simpa [linkTo] using Ne.symm ne
      simpa [linkTo,ab] using lt
    · have xp : (linkTo s a b bump).parent x = s.parent x := by simp [linkTo,xa]
      rw [xp]
      have nold : s.parent x ≠ x := xp ▸ ne
      have xn : x ≠ b := fun e => nold (by simpa [e] using hb)
      have old := hs.2 x nold
      simp only [linkTo, xn, false_and, if_false, Nat.add_zero]
      omega

def redirect (a b q : Fin n) : Fin n := if q = a then b else q

theorem linkTo_reach {s : State n} {a b x q : Fin n} {bump : Bool}
    (ne : a ≠ b) (ha : s.parent a = a) (hb : s.parent b = b)
    (h : Reach s.parent x q) :
    Reach (linkTo s a b bump).parent x (redirect a b q) := by
  obtain ⟨xs,w⟩ := h
  induction w with
  | @root x e =>
    by_cases xa : x = a
    · subst x
      have ep : (linkTo s a b bump).parent a = b := by simp [linkTo]
      have eb : (linkTo s a b bump).parent b = b := by simp [linkTo,Ne.symm ne,hb]
      change Reach _ a (if a = a then b else a)
      rw [if_pos rfl]
      refine ⟨[a], .step (by rw [ep]; exact Ne.symm ne) ?_⟩
      rw [ep]
      exact .root eb
    · simp [redirect,xa]
      exact ⟨[], .root (by simp [linkTo,xa,e])⟩
  | @step x q xs nroot w ih =>
    have xa : x ≠ a := fun e => nroot (by simpa [e] using ha)
    have ep : (linkTo s a b bump).parent x = s.parent x := by simp [linkTo,xa]
    obtain ⟨ls,wl⟩ := ih
    exact ⟨x::ls,.step (ep ▸ nroot) (ep.symm ▸ wl)⟩

def State.link (s : State n) (a b : Fin n) : State n :=
  if a = b then s
  else if s.rank b < s.rank a then linkTo s b a false
  else linkTo s a b (s.rank a == s.rank b)

def State.winner (s : State n) (a b : Fin n) : Fin n :=
  if s.rank b < s.rank a then a else b

theorem link_valid {s : State n} {a b : Fin n} (hs : s.Valid)
    (ha : s.parent a = a) (hb : s.parent b = b) : (s.link a b).Valid := by
  by_cases eq : a = b
  · simpa [State.link,eq] using hs
  · by_cases order : s.rank b < s.rank a
    · simp only [State.link,if_neg eq,if_pos order]
      exact linkTo_valid hs ha (by simpa [linkTo] using order)
    · simp only [State.link,if_neg eq,if_neg order]
      apply linkTo_valid hs hb
      by_cases ranks : s.rank a = s.rank b
      · simp [linkTo,ranks]
      · simp [linkTo,ranks]
        omega

/-- Labels are unchanged outside the two joined components, and both joined
components select the rank winner as their new representative. -/
def mergedLabel (s : State n) (a b q : Fin n) : Fin n :=
  if q = a ∨ q = b then s.winner a b else q

theorem link_reach {s : State n} {a b x q : Fin n}
    (ha : s.parent a = a) (hb : s.parent b = b) (h : Reach s.parent x q) :
    Reach (s.link a b).parent x (mergedLabel s a b q) := by
  by_cases eq : a = b
  · subst b
    by_cases q1 : q = a <;> simpa [State.link,mergedLabel,State.winner,q1] using h
  · by_cases order : s.rank b < s.rank a
    · simp only [State.link,if_neg eq,if_pos order]
      have g := linkTo_reach (bump := false) (Ne.symm eq) hb ha h
      by_cases q1 : q = a
      · subst q; simpa [mergedLabel,State.winner,order,redirect,eq] using g
      · simpa [mergedLabel,State.winner,order,redirect,q1] using g
    · simp only [State.link,if_neg eq,if_neg order]
      have g := linkTo_reach (bump := s.rank a == s.rank b) eq ha hb h
      by_cases q2 : q = b
      · subst q; simpa [mergedLabel,State.winner,order,redirect,Ne.symm eq] using g
      · simpa [mergedLabel,State.winner,order,redirect,q2] using g

def State.union (s : State n) (x y : Fin n) : Option (State n × ℕ) := do
  let (s₁,a,c₁) ← s.find x
  let (s₂,b,c₂) ← s₁.find y
  some (s₂.link a b, c₁+c₂+1)

theorem union_spec {s u : State n} {x y : Fin n} {cost : ℕ}
    (hs : s.Valid) (h : s.union x y = some (u,cost)) :
    u.Valid ∧ ∃ a b, Reach s.parent x a ∧ Reach s.parent y b ∧
      ∀ z q, Reach u.parent z q ↔
        ∃ old, Reach s.parent z old ∧ q = mergedLabel s a b old := by
  cases e : s.find x with
  | none => simp [State.union,e,Option.bind] at h
  | some out =>
    obtain ⟨s₁,a,c₁⟩ := out
    cases f : s₁.find y with
    | none => simp [State.union,e,f,Option.bind] at h
    | some out =>
      obtain ⟨s₂,b,c₂⟩ := out
      simp [State.union,e,f,Option.bind] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨v₁,w₁,_,rk₁,rel₁⟩ := find_spec hs e
      obtain ⟨v₂,w₂,_,rk₂,rel₂⟩ := find_spec v₁ f
      have rootA : s₂.parent a = a := by
        obtain ⟨_,w⟩ := (rel₂ x a).mpr ((rel₁ x a).mpr w₁)
        exact w.root_eq
      have rootB : s₂.parent b = b := by
        obtain ⟨_,w⟩ := (rel₂ y b).mpr w₂
        exact w.root_eq
      refine ⟨link_valid v₂ rootA rootB,a,b,w₁,(rel₁ y b).mp w₂,?_⟩
      intro z q
      have same : mergedLabel s₂ a b = mergedLabel s a b := by
        funext q'
        simp [mergedLabel,State.winner,rk₂,rk₁]
      constructor
      · rintro ⟨path,w⟩
        obtain ⟨old,ps,hz⟩ := follow_total hs z (s.cap+1) (by omega)
        have oldW : Reach s.parent z old := ⟨ps,follow_sound hz⟩
        have g := link_reach rootA rootB ((rel₂ z old).mpr ((rel₁ z old).mpr oldW))
        obtain ⟨ls,w'⟩ := g
        exact ⟨old,oldW,by simpa only [same] using w.unique w'⟩
      · rintro ⟨old,w,rfl⟩
        rw [← same]
        exact link_reach rootA rootB ((rel₂ z old).mpr ((rel₁ z old).mpr w))

end CLRS.DisjointSets.Forest
