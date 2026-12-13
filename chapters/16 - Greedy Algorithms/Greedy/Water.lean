import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeWhile

namespace CLRS.Greedy.Water

inductive Route (m goal : ℕ) (available : List ℕ) : ℕ → List ℕ → Prop where
  | finish : p ≤ goal → goal ≤ p+m → Route m goal available p []
  | stop : p < x → x ≤ p+m → x < goal → x ∈ available →
      Route m goal available x xs → Route m goal available p (x::xs)

theorem Route.map_available {m goal p : ℕ} {a b xs : List ℕ} (h : Route m goal a p xs)
    (sub : ∀ x ∈ a, x ∈ b) : Route m goal b p xs := by
  induction h with
  | finish h₁ h₂ => exact .finish h₁ h₂
  | stop h₁ h₂ h₃ h₄ _ ih => exact .stop h₁ h₂ h₃ (sub _ h₄) ih

theorem Route.advance {m goal p q : ℕ} {a xs : List ℕ} (h : Route m goal a p xs)
    (hpq : p ≤ q) (hqg : q ≤ goal) :
    ∃ ys, Route m goal a q ys ∧ ys.length ≤ xs.length ∧ (∀ y ∈ ys, q < y) := by
  induction h generalizing q with
  | finish _ reach => exact ⟨[],.finish hqg (by omega),by simp,by simp⟩
  | @stop p x xs hx reach hgoal hm tail ih =>
    by_cases qx : q < x
    · have ⟨ys,re,ln,ha⟩ := ih (q:=x) (Nat.le_refl _) (by omega)
      -- This branch needs no discarded prefix. Retain the original tail.
      have above {p : ℕ} {s : List ℕ} (r : Route m goal a p s) : ∀ y ∈ s, p < y := by
        induction r with
        | finish _ _ => simp
        | stop a b c d t ih =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact a
          · exact a.trans (ih y hy)
      refine ⟨x::xs,.stop qx (by omega) hgoal hm tail,le_rfl,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact qx
      · exact qx.trans (above tail y hy)
    · obtain ⟨ys,hy,hl,habove⟩ := ih (by omega) hqg
      exact ⟨ys,hy,hl.trans (Nat.le_succ _),habove⟩

theorem drop_prefix (bound : ℕ) (xs : List ℕ) (h : xs.Pairwise (· ≤ ·)) :
    ∀ x ∈ xs, bound < x ↔ x ∈ xs.dropWhile (fun y => decide (y ≤ bound)) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨cross,sorted⟩ := List.pairwise_cons.mp h
    intro x hx
    by_cases le : y ≤ bound
    · simp only [List.dropWhile_cons, decide_eq_true le, if_true]
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨fun h => (Nat.not_lt_of_ge le h).elim,?_⟩
        intro hy
        have := (List.dropWhile_sublist _).subset hy
        exact (ih sorted _ this).mpr hy
      · exact ih sorted x hx
    · simp only [List.dropWhile_cons, decide_eq_false le, if_false]
      refine ⟨fun _ => hx,fun _ => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact (Nat.lt_of_not_ge le).trans_le (cross _ hx)

def ready (bound : ℕ) (xs : List ℕ) := xs.takeWhile (fun y => decide (y ≤ bound))
def later (bound : ℕ) (xs : List ℕ) := xs.dropWhile (fun y => decide (y ≤ bound))

theorem split_length (bound : ℕ) (xs : List ℕ) :
    (ready bound xs).length + (later bound xs).length = xs.length := by
  simpa only [ready,later,List.length_append] using congrArg List.length
    (List.takeWhile_append_dropWhile (p:=fun y => decide (y ≤ bound)) (l:=xs))

theorem ready_iff {bound : ℕ} {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) {x : ℕ} :
    x ∈ ready bound xs ↔ x ∈ xs ∧ x ≤ bound := by
  change x ∈ List.takeWhile (fun y => decide (y ≤ bound)) xs ↔ _
  constructor
  · intro hm
    exact ⟨(List.takeWhile_sublist _).subset hm, of_decide_eq_true (List.mem_takeWhile_imp (p := fun y => decide (y ≤ bound)) hm)⟩
  · rintro ⟨hm,le⟩
    have parts : ready bound xs ++ later bound xs = xs :=
      List.takeWhile_append_dropWhile
    rw [← parts] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · exact (Nat.not_lt_of_ge le ((drop_prefix bound xs h x ((List.dropWhile_sublist _).subset hm)).mpr hm)).elim

theorem last_largest {xs : List ℕ} {x : ℕ} (hx : xs.getLast? = some x)
    (ord : xs.Pairwise (· ≤ ·)) :
    x ∈ xs ∧ ∀ y ∈ xs, y ≤ x := by
  have hm := List.mem_of_getLast? hx
  refine ⟨hm,?_⟩
  intro y hy
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    cases zs with
    | nil =>
      simp at hx hy
      omega
    | cons w ws =>
      have hx' : (w :: ws).getLast? = some x := by simpa using hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (List.pairwise_cons.mp ord).1 _ (List.mem_of_getLast? hx')
      · exact ih hx' (List.pairwise_cons.mp ord).2 (List.mem_of_getLast? hx') hy

def run (m goal : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0,_,_ => none
  | fuel+1,p,xs =>
    if goal ≤ p+m then some []
    else
      match (ready (p+m) xs).getLast? with
      | none => none
      | some x => (run m goal fuel x (later (p+m) xs)).map (x :: ·)

theorem run_optimal (m goal fuel p : ℕ) (xs route : List ℕ)
    (ord : xs.Pairwise (· ≤ ·)) (range : ∀ x ∈ xs, p < x ∧ x < goal)
    (size : xs.length < fuel) (feasible : Route m goal xs p route) :
    ∃ out, run m goal fuel p xs = some out ∧ Route m goal xs p out ∧ out.length ≤ route.length := by
  induction fuel generalizing p xs route with
  | zero => omega
  | succ fuel ih =>
    have pg : p ≤ goal := by cases feasible <;> omega
    by_cases direct : goal ≤ p+m
    · exact ⟨[],by simp [run,direct],.finish pg direct,Nat.zero_le _⟩
    · cases feasible with
      | finish _ h => contradiction
      | @stop p x route xp reach before hx tail =>
        have inPre := (ready_iff ord).mpr ⟨hx,reach⟩
        cases e : (ready (p+m) xs).getLast? with
        | none =>
          simp [List.getLast?_eq_none_iff.mp e] at inPre
        | some g =>
          have preOrd : (ready (p+m) xs).Pairwise (· ≤ ·) :=
            ord.sublist (List.takeWhile_sublist _)
          have ⟨hgm,largest⟩ := last_largest e preOrd
          have ⟨gin,gReach⟩ := (ready_iff ord).mp hgm
          have ⟨pg,gg⟩ := range g gin
          have gex := largest x inPre
          obtain ⟨alt,ok,len,above⟩ := tail.advance gex gg.le
          let rest := later (p+m) xs
          have ok' : Route m goal rest g alt := by
            -- Every stop retained by the exchange lies beyond g, so it
            -- cannot be in the consumed prefix.
            have shrink {p : ℕ} {ys : List ℕ} (r : Route m goal xs p ys)
                (h : ∀ z ∈ ys, z ∈ rest) : Route m goal rest p ys := by
              induction r with
              | finish a b => exact .finish a b
              | stop a b c d r ih =>
                exact .stop a b c (h _ (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
            have routeMem {start zs} (r : Route m goal xs start zs) : ∀ y ∈ zs, y ∈ xs := by
              induction r with
              | finish => simp
              | stop a b c d r ih =>
                intro y hy
                exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ d) (ih y)
            refine shrink ok (fun y hy => ?_)
            have yi := routeMem ok y hy
            have beyond : p+m < y := by
              by_cases le : y ≤ p+m
              · exact (Nat.not_lt_of_ge (largest y ((ready_iff ord).mpr ⟨yi,le⟩)) (above y hy)).elim
              · omega
            exact (drop_prefix (p+m) xs ord y yi).mp beyond
          have nextRange : ∀ z ∈ rest, g < z ∧ z < goal := by
            intro z hz
            have mem := (List.dropWhile_sublist _).subset hz
            exact ⟨gReach.trans_lt ((drop_prefix (p+m) xs ord z mem).mpr hz),(range z mem).2⟩
          have prePos : 0 < (ready (p+m) xs).length := List.length_pos_of_mem hgm
          have split := split_length (p+m) xs
          have restLen : rest.length < fuel := by dsimp [rest]; omega
          obtain ⟨out,sol,right,small⟩ := ih g rest alt
            (ord.sublist (List.dropWhile_sublist _)) nextRange restLen ok'
          refine ⟨g::out,by
              simp only [run,if_neg direct,e]
              change (run m goal fuel g rest).map (g :: ·) = _
              rw [sol]
              rfl,
            .stop pg gReach gg gin (right.map_available (fun z hz => (List.dropWhile_sublist _).subset hz)),?_⟩
          simp only [List.length_cons]; omega

def work (m goal : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0,_,_ => 0
  | fuel+1,p,xs =>
    if goal ≤ p+m then 1
    else
      let pre := ready (p+m) xs
      let c := 3*pre.length+1
      match pre.getLast? with
      | none => c
      | some x => c + work m goal fuel x (later (p+m) xs)

theorem work_linear (m goal fuel p : ℕ) (xs : List ℕ) :
    work m goal fuel p xs ≤ 4*xs.length+1 := by
  induction fuel generalizing p xs with
  | zero => simp [work]
  | succ f ih =>
    rw [work]
    split
    · omega
    · dsimp only
      split
      · have := split_length (p+m) xs
        omega
      · rename_i x h
        have pos : 0 < (ready (p+m) xs).length := List.length_pos_of_mem (List.mem_of_getLast? h)
        have eq := split_length (p+m) xs
        have := ih x (later (p+m) xs)
        omega

end CLRS.Greedy.Water
