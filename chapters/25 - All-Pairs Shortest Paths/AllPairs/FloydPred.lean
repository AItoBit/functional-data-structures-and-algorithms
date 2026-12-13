import Mathlib.Data.Fintype.EquivFin
import AllPairs.FloydInPlace
import Mathlib.Data.Fintype.Card

namespace CLRS.AllPairs.Floyd

abbrev Pred (α : Type) := α → α → Option α

def strict (old new : Option ℤ) : Bool :=
  match old, new with
  | none, some _ => true
  | some a, some b => decide (b < a)
  | _, _ => false

theorem least_new {a b : Option ℤ} (h : strict a b = true) : least a b = b := by
  cases a <;> cases b <;> simp [strict,least] at *
  rename_i a b
  omega

theorem least_old {a b : Option ℤ} (h : ¬ strict a b = true) : least a b = a := by
  cases a <;> cases b <;> simp [strict,least] at *
  rename_i a b
  exact h

theorem least_old_bound {a b : Option ℤ} {x : ℤ} (h : a = some x) :
    AtMost (least a b) x := (atMost_least _ _ _).mpr (.inl ⟨x,h,le_rfl⟩)

theorem least_new_bound {a b : Option ℤ} {x : ℤ} (h : b = some x) :
    AtMost (least a b) x := (atMost_least _ _ _).mpr (.inr ⟨x,h,le_rfl⟩)

theorem strict_drop {a b : Option ℤ} {x y : ℤ}
    (sa : a = some x) (ls : least a b = some y) (ss : strict a b = true) : y < x := by
  subst a
  rw [least_new ss] at ls
  subst b
  simpa [strict] using ss

def changed (k : α) (d : Weights α) (i j : α) : Bool :=
  strict (d i j) (plus (d i k) (d k j))

def predInitial [DecidableEq α] (w : Weights α) : Pred α :=
  fun i j => if i=j then none else (w i j).map fun _ => i

def predPivot (k : α) (d : Weights α) (p : Pred α) : Pred α :=
  fun i j => if changed k d i j then p k j else p i j

def predRecurrence [DecidableEq α] (w : Weights α) : List α → Pred α
  | [] => predInitial w
  | k::ks => predPivot k (recurrence w ks) (predRecurrence w ks)

/-- A predecessor edge has finite endpoint estimates and witnesses the
relaxation inequality. -/
def PredBound (w d : Weights α) (p : Pred α) : Prop :=
  ∀ i a b, p i b = some a →
    ∃ x y e, d i a = some x ∧ d i b = some y ∧ w a b = some e ∧ x+e ≤ y

theorem predInitial_bound [DecidableEq α] (w : Weights α) : PredBound w (initial w) (predInitial w) := by
  intro i a b sel
  by_cases e : i=b
  · simp [predInitial,e] at sel
  · cases h : w i b with
    | none => simp [predInitial,e,h] at sel
    | some y =>
      have ia : i=a := by simpa [predInitial,e,h] using sel
      subst a
      obtain ⟨x,ix,le⟩ := (atMost_least _ _ _).mpr (.inl ⟨0,by simp,le_rfl⟩ :
        AtMost (if i=i then some 0 else none) 0 ∨ AtMost (w i i) 0)
      exact ⟨x,y,y,ix,by simp [initial,e,h,least],h,by omega⟩

theorem predPivot_bound {w d : Weights α} {p : Pred α} (old : PredBound w d p) (k : α) :
    PredBound w (pivot k d) (predPivot k d p) := by
  intro i a b sel
  by_cases h : changed k d i b = true
  · obtain ⟨x,y,e,hka,hkb,edge,le⟩ := old k a b (by simpa [predPivot,h] using sel)
    cases hi : d i k with
    | none =>
      simp [changed,hi,plus,strict] at h
    | some z =>
      have b' : pivot k d i b = some (z+y) := by
        unfold pivot
        rw [least_new h,hi,hkb]
        rfl
      obtain ⟨a',ha,ale⟩ : AtMost (pivot k d i a) (z+x) :=
        least_new_bound (by rw [hi,hka]; rfl)
      exact ⟨a',z+y,e,ha,b',edge,by omega⟩
  · obtain ⟨x,y,e,ha,hb,edge,le⟩ := old i a b (by simpa [predPivot,h] using sel)
    obtain ⟨a',ha',ale⟩ : AtMost (pivot k d i a) x := least_old_bound ha
    exact ⟨a',y,e,ha',by unfold pivot; rw [least_old h,hb],edge,by omega⟩

inductive Chain (p : α → Option α) : α → α → Prop
  | nil (a : α) : Chain p a a
  | cons {a b c} : p b = some a → Chain p b c → Chain p a c

theorem Chain.trans {p : α → Option α} {a b c} (l : Chain p a b) (r : Chain p b c) :
    Chain p a c := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact .cons h (ih r)

def NoPredCycle (p : Pred α) : Prop :=
  ∀ i a b, p i b = some a → ¬ Chain (p i) b a

inductive PredWalk (w : Weights α) (p : α → Option α) : α → α → ℤ → Prop
  | nil (a : α) : PredWalk w p a a 0
  | cons : w a b = some d → p b = some a → PredWalk w p b c e → PredWalk w p a c (d+e)

theorem PredWalk.walk {w : Weights α} {p : α → Option α} {a b d}
    (h : PredWalk w p a b d) : Walk w a b d := by
  induction h with
  | nil a => exact .empty a
  | cons e _ _ ih => exact .comp (.edge e) ih

theorem chain_inequality {w d : Weights α} {p : Pred α} (bd : PredBound w d p)
    {i a b : α} (path : Chain (p i) a b) {x y : ℤ}
    (ha : d i a = some x) (hb : d i b = some y) :
    ∃ c, PredWalk w (p i) a b c ∧ x+c ≤ y := by
  induction path generalizing x y with
  | nil =>
    have e : x=y := Option.some.inj (ha.symm.trans hb)
    exact ⟨0,.nil _,by omega⟩
  | @cons a m b edge _ ih =>
    obtain ⟨u,v,c,dux,dvy,wc,le⟩ := bd i a m edge
    have eq : u=x := Option.some.inj (dux.symm.trans ha)
    obtain ⟨r,walk,lr⟩ := ih dvy hb
    exact ⟨c+r,.cons wc edge walk,by omega⟩

theorem cycle_tight {w d : Weights α} {p : Pred α} (ok : NoNegativeClosed w)
    (bd : PredBound w d p) {i a b : α}
    (edge : p i b = some a) (path : Chain (p i) b a) :
    ∃ x y e, d i a = some x ∧ d i b = some y ∧ w a b = some e ∧ x+e = y := by
  obtain ⟨x,y,e,ha,hb,he,le⟩ := bd i a b edge
  obtain ⟨r,walk,h⟩ := chain_inequality bd path hb ha
  have pos := ok a (e+r) (.comp (.edge he) walk.walk)
  exact ⟨x,y,e,ha,hb,he,by omega⟩

private theorem changed_propagates {w d : Weights α} {p : Pred α}
    (ok : NoNegativeClosed w) (bd : PredBound w d p) (k : α)
    {i a b : α} (edge : predPivot k d p i b = some a)
    (back : Chain (predPivot k d p i) b a) (ca : changed k d i a = true) :
    changed k d i b = true := by
  by_contra cb
  have oldEdge : p i b = some a := by simpa [predPivot,cb] using edge
  obtain ⟨ox,oy,e,oa,ob,we,le⟩ := bd i a b oldEdge
  obtain ⟨nx,ny,f,na,nb,wf,tight⟩ := cycle_tight ok (predPivot_bound bd k) edge back
  have eq : ny=oy :=
    Option.some.inj (nb.symm.trans ((least_old cb).trans ob))
  have eq' : f=e := Option.some.inj (wf.symm.trans we)
  have drop : nx < ox := strict_drop oa na ca
  omega

private theorem transfer_cycle {p q : α → Option α} {c : α → Bool}
    (step : ∀ a b, p b = some a → Chain p b a → c a = true → c b = true)
    (same : ∀ a b, p b = some a → c b = t → q b = some a)
    {a b : α} (path : Chain p a b) (back : Chain p b a)
    (h : c a = t ∧ c b = t) : Chain q a b := by
  induction path with
  | nil a => exact .nil a
  | @cons a m b edge rest ih =>
    have return' := rest.trans back
    have em : c m = t := by
      cases t with
      | true => exact step a m edge return' h.1
      | false =>
        by_contra nf
        have mt : c m = true := by cases hm : c m <;> simp_all
        have helper {x y} (p' : Chain p x y) (q' : Chain p y x) (hx : c x = true) : c y = true := by
          induction p' with
          | nil => exact hx
          | @cons x u y e p' ih' =>
            have huo := step x u e (p'.trans q') hx
            exact ih' (q'.trans (.cons e (.nil u))) huo
        have z := helper rest (back.trans (.cons edge (.nil m))) mt
        simp [h.2] at z
    exact .cons (same a m edge em) (ih (back.trans (.cons edge (.nil m))) ⟨em,h.2⟩)

theorem predPivot_acyclic {w d : Weights α} {p : Pred α}
    (ok : NoNegativeClosed w) (bd : PredBound w d p) (old : NoPredCycle p) (k : α) :
    NoPredCycle (predPivot k d p) := by
  intro i a b edge back
  let c := changed k d i
  have prop := @changed_propagates _ _ _ _ ok bd k i
  have closed := back.trans (.cons edge (.nil b))
  by_cases h : c b = true
  · have all {x y} (t : Chain (predPivot k d p i) x y)
        (r : Chain (predPivot k d p i) y x) : c x = true → c y = true := by
      intro hx
      induction t with
      | nil => exact hx
      | @cons x m y ed rest ih =>
        exact ih (r.trans (.cons ed (.nil m))) (prop ed (rest.trans r) hx)
    have ca := all back (.cons edge (.nil b)) h
    have ed : p k b = some a := by simpa [predPivot,c,h] using edge
    exact old k a b ed (transfer_cycle (t:=true)
      (fun a b e r h => prop e r h)
      (fun a b e h => by simpa [predPivot,c,h] using e)
      back (.cons edge (.nil b)) ⟨h,ca⟩)
  · have cb : c b = false := Bool.eq_false_iff.mpr h
    have ca : c a = false := Bool.eq_false_iff.mpr (fun x => h (prop edge back x))
    have ed : p i b = some a := by simpa [predPivot,c,cb] using edge
    exact old i a b ed (transfer_cycle (t:=false)
      (fun a b e r h => prop e r h)
      (fun a b e h => by simpa [predPivot,c,h] using e)
      back (.cons edge (.nil b)) ⟨cb,ca⟩)

theorem predInitial_acyclic [DecidableEq α] (w : Weights α) : NoPredCycle (predInitial w) := by
  intro i a b edge back
  have notLoop : ¬ i=b := by intro e; simp [predInitial,e] at edge
  have ha : i=a := by
    cases e : w i b with
    | none => simp [predInitial,notLoop,e] at edge
    | some x => simpa [predInitial,notLoop,e] using edge
  subst a
  cases back with
  | nil => exact notLoop rfl
  | @cons a m b h _ =>
    by_cases q : i=m
    · simp [predInitial,q] at h
    · cases e : w i m with
      | none => simp [predInitial,q,e] at h
      | some x => exact notLoop (by simpa [predInitial,q,e] using h)

theorem predRecurrence_bound [DecidableEq α] (w : Weights α) (ps : List α) :
    PredBound w (recurrence w ps) (predRecurrence w ps) := by
  induction ps with
  | nil => exact predInitial_bound w
  | cons k ks ih => exact predPivot_bound ih k

theorem predRecurrence_acyclic [DecidableEq α] (w : Weights α) (ok : NoNegativeClosed w)
    (ps : List α) : NoPredCycle (predRecurrence w ps) := by
  induction ps with
  | nil => exact predInitial_acyclic w
  | cons k ks ih => exact predPivot_acyclic ok (predRecurrence_bound w ks) ih k

def RootComplete (d : Weights α) (p : Pred α) : Prop :=
  ∀ i j x, d i j = some x → (p i j = none ↔ i=j)

theorem predInitial_roots [DecidableEq α] (w : Weights α) : RootComplete (initial w) (predInitial w) := by
  intro i j x h
  by_cases e : i=j
  · simp [predInitial,e]
  · have hj : w i j = some x := by simpa [initial,e,least] using h
    simp [predInitial,e,hj]

theorem predPivot_roots {d : Weights α} {p : Pred α}
    (root : RootComplete d p) (k : α)
    (diag : ∀ i, d i i = some 0) (diag' : ∀ i, pivot k d i i = some 0) :
    RootComplete (pivot k d) (predPivot k d p) := by
  intro i j x h
  by_cases e : changed k d i j = true
  · have notSource : i ≠ j := by
      intro q
      subst j
      have drop := strict_drop (a:=d i i) (b:=plus (d i k) (d k i)) (diag i) (diag' i) e
      omega
    have notPivot : k ≠ j := by
      intro q
      subst j
      simp only [changed,diag] at e
      cases hd : d i k <;> simp [hd,plus,strict] at e
    have fin : ∃ t, d k j = some t := by
      cases hj : d k j with
      | some t => exact ⟨t,rfl⟩
      | none => cases hi : d i k <;> simp [changed,hj,hi,plus,strict] at e
    obtain ⟨t,ht⟩ := fin
    simp [predPivot,e,root k j t ht,notSource,notPivot]
  · have old : d i j = some x := by
      have q := least_old (a:=d i j) (b:=plus (d i k) (d k j)) e
      exact q.symm.trans h
    simpa [predPivot,e] using root i j x old

theorem predRecurrence_roots (w : Weights (Fin n)) (ok : NoNegativeClosed w)
    (ps : List (Fin n)) : RootComplete (recurrence w ps) (predRecurrence w ps) := by
  induction ps with
  | nil => exact predInitial_roots w
  | cons k ks ih =>
    have zero (ts : List (Fin n)) (i : Fin n) : recurrence w ts i i = some 0 := by
      rw [← indexed_agrees]
      exact indexed_zero_diagonal w ok ts i
    exact predPivot_roots ih k (zero ks) (zero (k::ks))

private def PositiveChain (p : α → Option α) (a b : α) : Prop :=
  ∃ x, p x = some a ∧ Chain p x b

private theorem positive_wellFounded {p : α → Option α} [Finite α]
    (no : ∀ a b, p b = some a → ¬ Chain p b a) :
    WellFounded (PositiveChain p) := by
  letI : IsTrans α (PositiveChain p) := ⟨fun a b c l r => by
    obtain ⟨x,edge,left⟩ := l
    obtain ⟨y,e,right⟩ := r
    exact ⟨x,edge,left.trans (.cons e right)⟩⟩
  letI : IsIrrefl α (PositiveChain p) := ⟨fun a h => by
    obtain ⟨b,e,r⟩ := h
    exact no a b e r⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Predecessor chains for finite distances reach their source. Their
edges have the exact optimum cost, so the predecessor graph on the
reachable vertices is a rooted shortest-path tree. -/
theorem predecessors_shortest (w : Weights (Fin n)) (ok : NoNegativeClosed w)
    (ps : List (Fin n)) (i j : Fin n) (x : ℤ)
    (h : recurrence w ps i j = some x) :
    Chain (predRecurrence w ps i) i j ∧
      ∃ y, PredWalk w (predRecurrence w ps i) i j y ∧ y ≤ x := by
  let p := predRecurrence w ps i
  have bd := predRecurrence_bound w ps
  have rt := predRecurrence_roots w ok ps
  have wf := positive_wellFounded (predRecurrence_acyclic w ok ps i)
  have path : Chain p i j := by
    induction j using wf.induction generalizing x with
    | h j ih =>
      cases e : p j with
      | none =>
        have q := (rt i j x h).mp e
        subst j
        exact .nil _
      | some a =>
        obtain ⟨u,v,c,ha,_,_,_⟩ := bd i a j e
        have r := ih a ⟨j,e,.nil _⟩ u ha
        exact r.trans (.cons e (.nil _))
  have hi : recurrence w ps i i = some 0 := by
    rw [← indexed_agrees]
    exact indexed_zero_diagonal w ok ps i
  exact ⟨path,by simpa using chain_inequality bd path hi h⟩

theorem final_predecessors_tree (w : Weights (Fin n)) (ok : NoNegativeClosed w)
    (i j : Fin n) (x : ℤ)
    (h : view (run w) i j = some x) :
    PredWalk w (predRecurrence w (List.finRange n).reverse i) i j x := by
  have hh : recurrence w (List.finRange n).reverse i j = some x := by
    simpa only [run,indexed_agrees] using h
  obtain ⟨_,y,path,le⟩ := predecessors_shortest w ok _ i j x hh
  have min := (run_some w ok i j x h).2 y path.walk
  have e := le_antisymm le min
  exact e ▸ path

end CLRS.AllPairs.Floyd
