import Greedy.Deadlines

namespace CLRS.Greedy.Deadlines.LatestSlot

open Finset

variable {E : Type*}

def choose (deadline : ℕ) (free : Finset ℕ) (nonempty : free.Nonempty) : ℕ :=
  if h : (free.filter (· ≤ deadline)).Nonempty then (free.filter (· ≤ deadline)).max' h
  else free.max' nonempty

theorem choose_mem (deadline : ℕ) (free : Finset ℕ) (nonempty : free.Nonempty) :
    choose deadline free nonempty ∈ free := by
  unfold choose
  split
  · exact (mem_filter.mp (max'_mem _ _)).1
  · exact max'_mem _ _

theorem choose_spec (deadline : ℕ) (free : Finset ℕ) (nonempty : free.Nonempty) :
    let j := choose deadline free nonempty
    (j ≤ deadline ∧ ∀ k ∈ free, k ≤ deadline → k ≤ j) ∨
      (∀ k ∈ free, deadline < k) ∧ ∀ k ∈ free, k ≤ j := by
  unfold choose
  split
  · rename_i h
    left
    exact ⟨(mem_filter.mp (max'_mem (free.filter (· ≤ deadline)) h)).2, fun k hk kd => le_max' _ _ (mem_filter.mpr ⟨hk,kd⟩)⟩
  · rename_i h
    right
    refine ⟨fun k hk => ?_,fun k hk => le_max' _ _ hk⟩
    apply Nat.lt_of_not_ge
    intro kd
    exact h ⟨k,mem_filter.mpr ⟨hk,kd⟩⟩

def saving (d p : E → ℕ) (task : E) (slot : ℕ) : ℕ :=
  if slot ≤ d task then p task else 0

theorem earlier_saves (d p : E → ℕ) (task : E) {j k : ℕ} (h : j ≤ k) :
    saving d p task k ≤ saving d p task j := by
  unfold saving
  split <;> split <;> omega

/-- Assigning a highest-penalty remaining task to the chosen slot can be
enforced by a swap without reducing the objective. -/
theorem swap_nondecreasing (d p : E → ℕ) (a b : E) (free : Finset ℕ)
    (nonempty : free.Nonempty) {k : ℕ} (hk : k ∈ free) (priority : p b ≤ p a) :
    let j := choose (d a) free nonempty
    saving d p a k + saving d p b j ≤ saving d p a j + saving d p b k := by
  let j := choose (d a) free nonempty
  have hj : j ∈ free := choose_mem _ _ _
  rcases choose_spec (d a) free nonempty with ⟨early,maximum⟩ | ⟨late,maximum⟩
  · change j ≤ d a at early
    change ∀ k ∈ free, k ≤ d a → k ≤ j at maximum
    by_cases old : k ≤ d a
    · have h := earlier_saves d p b (maximum k hk old)
      change saving d p a k + saving d p b j ≤ saving d p a j + saving d p b k
      simp only [saving, if_pos old, if_pos early]
      exact Nat.add_le_add_left h _
    · change saving d p a k + saving d p b j ≤ saving d p a j + saving d p b k
      simp only [saving, if_neg old, if_pos early, zero_add]
      split <;> split <;> omega
  · change ∀ k ∈ free, k ≤ j at maximum
    have h := earlier_saves d p b (maximum k hk)
    change saving d p a k + saving d p b j ≤ saving d p a j + saving d p b k
    simp only [saving, if_neg (not_le_of_gt (late k hk)), if_neg (not_le_of_gt (late j hj)), zero_add]
    exact h

/-- The latest-slot implementation. If the caller provides too few slots, the
result consists of the assignments made before all slots were exhausted. -/
def schedule (d : E → ℕ) : List E → Finset ℕ → List (E × ℕ)
  | [], _ => []
  | a::as, free =>
    if h : free.Nonempty then
      let j := choose (d a) free h
      (a,j) :: schedule d as (free.erase j)
    else []

theorem slots_injective (d : E → ℕ) (tasks : List E) (free : Finset ℕ) :
    (((schedule d tasks free).map Prod.snd).Nodup) ∧
      ∀ j ∈ (schedule d tasks free).map Prod.snd, j ∈ free := by
  induction tasks generalizing free with
  | nil => simp [schedule]
  | cons a as ih =>
    unfold schedule
    split
    · rename_i h
      let j := choose (d a) free h
      obtain ⟨nd,sub⟩ := ih (free.erase j)
      change (j :: ((schedule d as (free.erase j)).map Prod.snd)).Nodup ∧ _
      refine ⟨List.nodup_cons.mpr ⟨fun hm => (not_mem_erase _ _) (sub j hm),nd⟩,?_⟩
      intro k hk
      simp only [List.map_cons,List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact choose_mem _ _ _
      · exact mem_of_mem_erase (sub k hk)
    · simp


def score (d p : E → ℕ) (asgn : List (E × ℕ)) : ℕ :=
  (asgn.map fun (a,j) => saving d p a j).sum

theorem swap_into_head (d p : E → ℕ) (a : E) (free : Finset ℕ)
    (nonempty : free.Nonempty) (k : ℕ) (hk : k ∈ free) :
    let j := choose (d a) free nonempty
    ∀ (tasks : List E) (slots : List ℕ), tasks.length = slots.length → j ∈ slots →
      (∀ b ∈ tasks, p b ≤ p a) →
      ∃ newSlots, (j::newSlots).Perm (k::slots) ∧
        saving d p a k + score d p (tasks.zip slots) ≤
          saving d p a j + score d p (tasks.zip newSlots) := by
  let j := choose (d a) free nonempty
  dsimp only
  intro tasks
  induction tasks with
  | nil =>
    intro slots len mem _
    cases slots <;> simp_all
  | cons b tasks ih =>
    intro slots len hj ord
    cases slots with
    | nil => simp at len
    | cons l slots =>
      have lens : tasks.length = slots.length := by simpa using len
      by_cases eq : j = l
      · subst l
        refine ⟨k :: slots, List.Perm.swap _ _ _,?_⟩
        change saving d p a k + (saving d p b j + score d p (tasks.zip slots)) ≤
          saving d p a j + (saving d p b k + score d p (tasks.zip slots))
        have mono := swap_nondecreasing d p a b free nonempty hk (ord b (by simp))
        change saving d p a k + saving d p b j ≤ saving d p a j + saving d p b k at mono
        omega
      · obtain ⟨ss,perm,gain⟩ := ih slots lens ((List.mem_cons.mp hj).resolve_left eq)
          (fun x hx => ord x (by simp [hx]))
        refine ⟨l::ss, ?_, ?_⟩
        · exact (List.Perm.swap l j ss).trans ((perm.cons l).trans (List.Perm.swap k l slots))
        · change saving d p a k + (saving d p b l + score d p (tasks.zip slots)) ≤
              saving d p a j + (saving d p b l + score d p (tasks.zip ss))
          change saving d p a k + score d p (tasks.zip slots) ≤
              saving d p a j + score d p (tasks.zip ss) at gain
          omega

/-- Among schedules formed by assigning the tasks to distinct available slots,
the latest-slot schedule maximizes saved penalty. -/
theorem schedule_optimal (d p : E → ℕ) (tasks : List E) (free : Finset ℕ)
    (ord : tasks.Pairwise (fun a b => p b ≤ p a))
    (slots : List ℕ) (len : tasks.length = slots.length)
    (distinct : slots.Nodup) (same : slots.toFinset = free) :
    score d p (tasks.zip slots) ≤ score d p (schedule d tasks free) := by
  induction tasks generalizing free slots with
  | nil => simp [schedule,score]
  | cons a tasks ih =>
    cases slots with
    | nil => simp at len
    | cons k slots =>
      have hk : k ∈ free := by rw [← same]; simp
      have ne : free.Nonempty := ⟨k,hk⟩
      let j := choose (d a) free ne
      have hj : j ∈ free := choose_mem _ _ _
      have len' : tasks.length = slots.length := by simpa using len
      have ord' := List.pairwise_cons.mp ord
      obtain ⟨ss,perm,bound⟩ : ∃ ss : List ℕ, (j::ss).Perm (k::slots) ∧
          score d p ((a::tasks).zip (k::slots)) ≤ score d p ((a::tasks).zip (j::ss)) := by
        have mem : j ∈ k::slots := by simpa [← same] using hj
        rcases List.mem_cons.mp mem with eq | hm
        · exact ⟨slots,by rw [eq],by rw [eq]⟩
        · obtain ⟨ss,perm,gain⟩ := swap_into_head d p a free ne k hk tasks slots len' hm ord'.1
          exact ⟨ss,perm,by simpa [score] using gain⟩
      have nd := perm.nodup_iff.mpr distinct
      have sslen : tasks.length = ss.length := by have p := perm.length_eq; simp at p; omega
      have ssfree : ss.toFinset = free.erase j := by
        ext t
        have memEq := perm.mem_iff (a := t)
        have hnd := List.nodup_cons.mp nd
        simp only [mem_erase,List.mem_toFinset,← same, ← memEq,List.mem_cons]
        constructor
        · intro ht
          exact ⟨fun eq => hnd.1 (eq ▸ ht),Or.inr ht⟩
        · rintro ⟨h, rfl | m⟩
          · exact (h rfl).elim
          · exact m
      have opt := ih (free.erase j) ord'.2 ss sslen (List.nodup_cons.mp nd).2 ssfree
      apply bound.trans
      simp only [schedule, dif_pos ne,List.zip_cons_cons,score,List.map_cons,List.sum_cons]
      exact Nat.add_le_add_left opt _

end CLRS.Greedy.Deadlines.LatestSlot
