import Greedy.CompletionTime
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Filter

namespace CLRS.Greedy.CompletionTime

open Multiset

/-- Keeping a zero for every completed job makes subset cardinalities comparable. -/
def Dominates (A B : Multiset ℕ) : Prop :=
  ∀ s ≤ B, ∃ r ≤ A, r.card = s.card ∧ r.sum ≤ s.sum

def Live (s : Multiset ℕ) : ℕ := (s.filter (fun x => 0 < x)).card

inductive Service : Multiset ℕ → Multiset ℕ → Prop where
  | idle (s : Multiset ℕ) : Service s s
  | work (p : ℕ) (s : Multiset ℕ) (hp : 0 < p) :
    Service (p ::ₘ s) ((p-1) ::ₘ s)

inductive ShortestService : Multiset ℕ → Multiset ℕ → Prop where
  | idle (s : Multiset ℕ) (h : ∀ p ∈ s, p = 0) : ShortestService s s
  | work (p : ℕ) (s : Multiset ℕ) (hp : 0 < p)
      (h : ∀ q ∈ s, 0 < q → p ≤ q) :
    ShortestService (p ::ₘ s) ((p-1) ::ₘ s)

theorem dominates_refl (s : Multiset ℕ) : Dominates s s :=
  fun t h => ⟨t,h,rfl,le_rfl⟩

theorem positive_member {s : Multiset ℕ} (h : 0 < s.sum) : ∃ p ∈ s, 0 < p := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons p s ih =>
    by_cases hp : 0 < p
    · exact ⟨p,by simp,hp⟩
    · have h' : 0 < s.sum := by simpa [Nat.eq_zero_of_not_pos hp] using h
      obtain ⟨q,hq,hq'⟩ := ih h'
      exact ⟨q,Multiset.mem_cons_of_mem hq,hq'⟩

theorem positive_sum {p : ℕ} {s : Multiset ℕ} (h : p ∈ s) (hp : 0 < p) : 0 < s.sum := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem h
  simp only [Multiset.sum_cons]
  omega

theorem dominates_release {A B : Multiset ℕ} (h : Dominates A B) (p : ℕ) :
    Dominates (p ::ₘ A) (p ::ₘ B) := by
  intro s hs
  by_cases hp : p ∈ s
  · obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hp
    obtain ⟨r,hr,c,w⟩ := h t ((Multiset.cons_le_cons_iff p).mp hs)
    exact ⟨p ::ₘ r,Multiset.cons_le_cons p hr,by simp [c],by simp [w]⟩
  · obtain ⟨r,hr,c,w⟩ := h s ((Multiset.le_cons_of_not_mem hp).mp hs)
    exact ⟨r,hr.trans (Multiset.le_cons_self _ _),c,w⟩

theorem add_release {A B : Multiset ℕ} (r : List ℕ) (h : Dominates A B) :
    Dominates ((r : Multiset ℕ) + A) ((r : Multiset ℕ) + B) := by
  induction r with
  | nil => simpa using h
  | cons p r ih =>
    change Dominates ((p ::ₘ (r : Multiset ℕ)) + A) ((p ::ₘ (r : Multiset ℕ)) + B)
    simpa only [Multiset.cons_add] using dominates_release ih p

theorem service_lift {B C : Multiset ℕ} (h : Service B C) (s : Multiset ℕ) (hs : s ≤ C) :
    ∃ t ≤ B, t.card = s.card ∧ t.sum ≤ s.sum + 1 := by
  cases h with
  | idle => exact ⟨s,hs,rfl,by omega⟩
  | work p b hp =>
    by_cases hm : p-1 ∈ s
    · obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hm
      refine ⟨p ::ₘ r,Multiset.cons_le_cons _ ((Multiset.cons_le_cons_iff _).mp hs),by simp,?_⟩
      simp only [Multiset.sum_cons]
      omega
    · exact ⟨s,((Multiset.le_cons_of_not_mem hm).mp hs).trans (Multiset.le_cons_self _ _),rfl,by omega⟩

theorem shortest_improves {A C : Multiset ℕ} (h : ShortestService A C)
    (r : Multiset ℕ) (hr : r ≤ A) : ∃ s ≤ C, s.card = r.card ∧ s.sum ≤ r.sum - 1 := by
  cases h with
  | idle a ha =>
    refine ⟨r,hr,rfl,?_⟩
    suffices z : r.sum = 0 by omega
    by_contra hn
    obtain ⟨p,hp,hpos⟩ := positive_member (s:=r) (by omega)
    exact (Nat.ne_of_gt hpos) (ha p (Multiset.mem_of_le hr hp))
  | work p a hp ha =>
    by_cases hm : p ∈ r
    · obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hm
      refine ⟨(p-1) ::ₘ t,Multiset.cons_le_cons _ ((Multiset.cons_le_cons_iff _).mp hr),by simp,?_⟩
      simp only [Multiset.sum_cons]
      omega
    · have sub := (Multiset.le_cons_of_not_mem hm).mp hr
      by_cases rs : 0 < r.sum
      · obtain ⟨q,hq,hpos⟩ := positive_member rs
        have pq := ha q (Multiset.mem_of_le sub hq) hpos
        obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hq
        have ta : t ≤ a := (Multiset.le_cons_self _ _).trans sub
        refine ⟨(p-1) ::ₘ t,Multiset.cons_le_cons _ ta,by simp,?_⟩
        simp only [Multiset.sum_cons]
        omega
      · exact ⟨r,sub.trans (Multiset.le_cons_self _ _),rfl,by omega⟩

theorem dominates_service {A A' B B' : Multiset ℕ} (h : Dominates A B)
    (a : ShortestService A A') (b : Service B B') : Dominates A' B' := by
  intro s hs
  obtain ⟨t,ht,tc,tw⟩ := service_lift b s hs
  obtain ⟨r,hr,rc,rw⟩ := h t ht
  obtain ⟨q,hq,qc,qw⟩ := shortest_improves a r hr
  exact ⟨q,hq,qc.trans (rc.trans tc),by omega⟩

theorem dominates_live {A B : Multiset ℕ} (h : Dominates A B) (c : A.card = B.card) :
    Live A ≤ Live B := by
  let z (S : Multiset ℕ) := S.filter (fun x => ¬0 < x)
  have size (S : Multiset ℕ) : Live S + (z S).card = S.card := by
    exact (Multiset.card_add _ _).symm.trans (congrArg Multiset.card (Multiset.filter_add_not _ _))
  have bz : (z B).sum = 0 := by
    by_contra nz
    obtain ⟨p,hp,hpos⟩ := positive_member (s:=z B) (by omega)
    exact (Multiset.mem_filter.mp hp).2 hpos
  obtain ⟨r,hr,rc,rw⟩ := h (z B) (Multiset.filter_le _ _)
  have sub : r ≤ z A := by
    have e : r.filter (fun x => ¬0 < x) = r := by
      apply Multiset.filter_eq_self.mpr
      intro p hp hpos
      have rs := positive_sum hp hpos
      omega
    rw [← e]
    exact Multiset.filter_le_filter _ hr
  have cards := Multiset.card_le_card sub
  have a := size A
  have b := size B
  omega

/-- A tick serves one job of minimum positive remaining processing time. -/
def shortestTick (state : List ℕ) : List ℕ :=
  match (state.filter (fun x => decide (0 < x))).min? with
  | none => state
  | some p => (p-1) :: state.erase p

theorem shortestTick_spec (state : List ℕ) :
    ShortestService (state : Multiset ℕ) (shortestTick state : Multiset ℕ) := by
  unfold shortestTick
  split
  · next h =>
    apply ShortestService.idle
    intro p hp
    have empty := List.min?_eq_none_iff.mp h
    by_contra hn
    have proof : p ∈ state.filter (fun x => decide (0 < x)) :=
      List.mem_filter.mpr ⟨hp,decide_eq_true (by omega)⟩
    simp [empty] at proof
  · next p h =>
    obtain ⟨hp,least⟩ := (List.min?_eq_some_iff (fun _ => le_rfl) min_choice
      (fun a b c => min_def b c ▸ (le_min_iff : a ≤ min b c ↔ _))).mp h
    have m := List.mem_filter.mp hp
    have cardeq : p ::ₘ ((state.erase p : List ℕ) : Multiset ℕ) = (state : Multiset ℕ) := by
      rw [← Multiset.coe_erase]
      exact Multiset.cons_erase m.1
    change ShortestService (state : Multiset ℕ) ((p-1) ::ₘ (state.erase p : List ℕ))
    rw [← cardeq]
    apply ShortestService.work p _ (of_decide_eq_true m.2)
    intro q hq hpos
    exact least q (List.mem_filter.mpr ⟨List.mem_of_mem_erase hq,decide_eq_true hpos⟩)

theorem shortest_service {A B : Multiset ℕ} (h : ShortestService A B) : Service A B := by
  cases h with
  | idle _ => exact .idle _
  | work p s hp h => exact .work p s hp

theorem shortest_card {A B : Multiset ℕ} (h : ShortestService A B) : B.card = A.card := by
  cases h <;> simp

theorem service_card {A B : Multiset ℕ} (h : Service A B) : B.card = A.card := by
  cases h <;> simp

/-- Each list of releases gives the processing times of jobs arriving at one tick.
The charge for a tick is the number unfinished after its releases and before service. -/
def runShortest (state : List ℕ) : List (List ℕ) → Multiset ℕ × ℕ
  | [] => (state,0)
  | released :: rest =>
    let ready := released ++ state
    let final := runShortest (shortestTick ready) rest
    (final.1,Live (ready : Multiset ℕ) + final.2)

inductive Feasible : Multiset ℕ → List (List ℕ) → Multiset ℕ → ℕ → Prop where
  | done (state : Multiset ℕ) : Feasible state [] state 0
  | tick (state : Multiset ℕ) (released : List ℕ) (rest : List (List ℕ))
      (next final : Multiset ℕ) (cost : ℕ)
      (step : Service ((released : Multiset ℕ) + state) next)
      (later : Feasible next rest final cost) :
    Feasible state (released :: rest) final (Live ((released : Multiset ℕ) + state) + cost)

theorem shortest_feasible (state : List ℕ) (releases : List (List ℕ)) :
    Feasible (state : Multiset ℕ) releases (runShortest state releases).1
      (runShortest state releases).2 := by
  induction releases generalizing state with
  | nil => exact Feasible.done _
  | cons released rest ih =>
    let ready := released ++ state
    exact .tick _ _ _ _ _ _ (shortest_service (shortestTick_spec ready)) (ih _)

theorem shortest_run_bound {state final : Multiset ℕ} {releases : List (List ℕ)} {cost : ℕ}
    (h : Feasible state releases final cost) (greedy : List ℕ)
    (dom : Dominates (greedy : Multiset ℕ) state) (card : greedy.length = state.card) :
    (runShortest greedy releases).2 ≤ cost ∧ Live (runShortest greedy releases).1 ≤ Live final := by
  induction h generalizing greedy with
  | done state => exact ⟨Nat.zero_le _,dominates_live dom card⟩
  | tick state released rest next final cost step later ih =>
    let ready := released ++ greedy
    have domReady : Dominates (ready : Multiset ℕ) ((released : Multiset ℕ) + state) := by
      simpa only [ready,Multiset.coe_add] using add_release released dom
    have cardReady : (ready : Multiset ℕ).card = ((released : Multiset ℕ) + state).card := by
      simp only [ready,Multiset.coe_card,List.length_append,Multiset.card_add,card]
    have sr := shortestTick_spec ready
    obtain ⟨cb,fb⟩ := ih (shortestTick ready) (dominates_service domReady sr step)
      ((shortest_card sr).trans (cardReady.trans (service_card step).symm))
    exact ⟨Nat.add_le_add (dominates_live domReady cardReady) cb,fb⟩

/-- Releases are supplied in discrete time. Among complete schedules over the
same horizon, SRPT minimizes total flow time. Adding the fixed sum of release
times converts total flow time to total completion time. -/
theorem shortest_remaining_optimal (releases : List (List ℕ))
    (final : Multiset ℕ) (cost : ℕ) (h : Feasible 0 releases final cost)
    (finished : Live final = 0) :
    Feasible 0 releases (runShortest [] releases).1 (runShortest [] releases).2 ∧
      Live (runShortest [] releases).1 = 0 ∧ (runShortest [] releases).2 ≤ cost := by
  have ⟨c,f⟩ := shortest_run_bound h [] (dominates_refl 0) rfl
  exact ⟨shortest_feasible [] releases,Nat.eq_zero_of_le_zero (finished ▸ f),c⟩

theorem shortest_service_sum {A B : Multiset ℕ} (h : ShortestService A B) :
    B.sum = A.sum - 1 := by
  cases h with
  | idle s zero =>
    suffices z : A.sum = 0 by omega
    by_contra hn
    obtain ⟨p,hp,hpos⟩ := positive_member (s:=A) (by omega)
    exact (Nat.ne_of_gt hpos) (zero p hp)
  | work p s hp least =>
    simp only [Multiset.sum_cons]
    omega

theorem remaining_le_work (state : List ℕ) (releases : List (List ℕ)) :
    (runShortest state releases).1.sum ≤ state.sum + (releases.map List.sum).sum := by
  induction releases generalizing state with
  | nil => simp [runShortest]
  | cons released rest ih =>
    let ready := released ++ state
    have step := shortest_service_sum (shortestTick_spec ready)
    change (shortestTick ready).sum = ready.sum - 1 at step
    have bound := ih (shortestTick ready)
    change (runShortest (shortestTick ready) rest).1.sum ≤ _
    rw [step] at bound
    simp only [ready,List.sum_append] at bound ⊢
    simp only [List.map_cons,List.sum_cons]
    omega

theorem run_append_state (state : List ℕ) (a b : List (List ℕ)) :
    ∃ middle : List ℕ, (runShortest state a).1 = (middle : Multiset ℕ) ∧
      (runShortest state (a ++ b)).1 = (runShortest middle b).1 := by
  induction a generalizing state with
  | nil => exact ⟨state,rfl,rfl⟩
  | cons released a ih => exact ih (shortestTick (released ++ state))

theorem drain_sum (state : List ℕ) (ticks : ℕ) :
    (runShortest state (List.replicate ticks [])).1.sum = state.sum - ticks := by
  induction ticks generalizing state with
  | zero => simp [runShortest]
  | succ ticks ih =>
    have step := shortest_service_sum (shortestTick_spec state)
    change (shortestTick state).sum = state.sum - 1 at step
    rw [List.replicate_succ]
    change (runShortest (shortestTick state) (List.replicate ticks [])).1.sum = _
    rw [ih,step]
    omega

def paddedReleases (releases : List (List ℕ)) : List (List ℕ) :=
  releases ++ List.replicate (releases.map List.sum).sum []

theorem padded_complete (releases : List (List ℕ)) :
    Live (runShortest [] (paddedReleases releases)).1 = 0 := by
  obtain ⟨mid,ea,eb⟩ := run_append_state [] releases (List.replicate (releases.map List.sum).sum [])
  have bound := remaining_le_work [] releases
  rw [ea] at bound
  change mid.sum ≤ 0 + (releases.map List.sum).sum at bound
  have zero : (runShortest [] (paddedReleases releases)).1.sum = 0 := by
    unfold paddedReleases
    rw [eb,drain_sum]
    omega
  unfold Live
  rw [Multiset.card_eq_zero,Multiset.filter_eq_nil]
  intro q hq hpos
  have hs := positive_sum hq hpos
  omega

end CLRS.Greedy.CompletionTime
