import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

namespace CLRS.Greedy.Caching

variable {α : Type} [DecidableEq α]

def miss (s : Finset α) (x : α) : ℕ := if x ∈ s then 0 else 1

inductive Run (k : ℕ) : Finset α → List α → ℕ → Prop
  | nil : Run k s [] 0
  | cons : t ⊆ insert x s → t.card ≤ k → Run k t xs n →
      Run k s (x :: xs) (miss s x + n)

theorem optimal_substructure {k n : ℕ} {s t : Finset α} {x : α} {xs : List α}
    (sub : t ⊆ insert x s) (cap : t.card ≤ k) (_run : Run k t xs n)
    (best : ∀ c, Run k s (x :: xs) c → miss s x + n ≤ c) :
    ∀ c, Run k t xs c → n ≤ c := by
  intro c r
  exact Nat.le_of_add_le_add_left (best _ (.cons sub cap r))

def next (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else 1 + next x ys

theorem next_bound (x : α) (xs : List α) : next x xs ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [next, List.length_cons]
    split <;> omega

def furthest (xs : List α) (x : α) : List α → α
  | [] => x
  | y :: ys => furthest xs (if next x xs ≤ next y xs then y else x) ys

theorem furthest_spec (xs : List α) (x : α) (cs : List α) :
    furthest xs x cs ∈ x :: cs ∧
      ∀ y ∈ x :: cs, next y xs ≤ next (furthest xs x cs) xs := by
  induction cs generalizing x with
  | nil => simp [furthest]
  | cons c cs ih =>
    by_cases h : next x xs ≤ next c xs
    · simp only [furthest, if_pos h]
      obtain ⟨hm, max⟩ := ih c
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.trans (max _ (by simp))
      · exact max y hy
    · simp only [furthest, if_neg h]
      obtain ⟨hm, max⟩ := ih x
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hm with hm | hm
        · exact List.mem_cons.mpr (.inl hm)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact max _ (by simp)
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact (Nat.le_of_not_ge h).trans (max _ (by simp))
          · exact max y (List.mem_cons_of_mem _ hy)

/-- If capacity is exceeded, the requested page is itself a candidate for
eviction, modeling a miss served without putting that page in the cache. -/
def plan (k : ℕ) (s : List α) : List α → List (Option α) × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let available := (x :: s).dedup
    if available.length ≤ k then
      let (evictions, cost) := plan k available xs
      (none :: evictions, miss s.toFinset x + cost)
    else
      let q := furthest xs x s
      let (evictions, cost) := plan k (available.filter fun y => y != q) xs
      (some q :: evictions, miss s.toFinset x + cost)

theorem plan_valid (k : ℕ) (s : List α) (xs : List α) (hs : s.toFinset.card ≤ k) :
    Run k s.toFinset xs (plan k s xs).2 := by
  induction xs generalizing s with
  | nil => exact .nil
  | cons x xs ih =>
    let a := (x :: s).dedup
    have nd : a.Nodup := List.nodup_dedup _
    have eq : a.toFinset = insert x s.toFinset := by ext y; simp [a]
    have ca : a.toFinset.card = a.length := List.toFinset_card_of_nodup nd
    by_cases h : a.length ≤ k
    · have hcap : a.toFinset.card ≤ k := ca ▸ h
      have sub : a.toFinset ⊆ insert x s.toFinset := eq.le
      simpa only [plan, if_pos (show (x :: s).dedup.length ≤ k from h)] using Run.cons sub hcap (ih a hcap)
    · let q := furthest xs x s
      have qm : q ∈ a := by simpa [a, q] using (furthest_spec xs x s).1
      have ea : (a.filter fun y => y != q).toFinset = a.toFinset.erase q := by ext y; simp [and_comm]
      have hc := Finset.card_insert_le (s := s.toFinset) (a := x)
      rw [← eq, ca] at hc
      have hcap : (a.filter fun y => y != q).toFinset.card ≤ k := by
        rw [ea, Finset.card_erase_of_mem (by simpa using qm), ca]
        omega
      have sub : (a.filter fun y => y != q).toFinset ⊆ insert x s.toFinset := by
        rw [ea, ← eq]
        exact Finset.erase_subset _ _
      simpa only [plan, if_neg (show ¬ (x :: s).dedup.length ≤ k from h)] using Run.cons sub hcap (ih (a.filter fun y => y != q) hcap)

theorem simulate {k : ℕ} {b : Finset α} {xs : List α} {n : ℕ}
    (r : Run k b xs n) (a : Finset α) :
    ∃ c, Run k a xs c ∧ c ≤ n + (b \ a).card := by
  induction r generalizing a with
  | nil => exact ⟨0, .nil, Nat.zero_le _⟩
  | @cons t x b xs n st cap run ih =>
    let u := t ∩ insert x a
    have hu : u ⊆ insert x a := Finset.inter_subset_right
    have hcap : u.card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans cap
    obtain ⟨c, rc, bound⟩ := ih u
    refine ⟨miss a x + c, .cons hu hcap rc, ?_⟩
    have sub : t \ u ⊆ (b \ a).erase x := by
      intro y hy
      obtain ⟨inT, outU⟩ := Finset.mem_sdiff.mp hy
      have out : y ∉ insert x a := fun g => outU (Finset.mem_inter.mpr ⟨inT, g⟩)
      have ne : y ≠ x := fun e => out (Finset.mem_insert.mpr (.inl e))
      have inB := (Finset.mem_insert.mp (st inT)).resolve_left ne
      have notA : y ∉ a := fun g => out (Finset.mem_insert.mpr (.inr g))
      exact Finset.mem_erase.mpr ⟨ne, Finset.mem_sdiff.mpr ⟨inB, notA⟩⟩
    have le := Finset.card_le_card sub
    have le' := Finset.card_le_card (Finset.erase_subset x (b \ a))
    by_cases ha : x ∈ a
    · simp [miss, ha]; omega
    · by_cases hb : x ∈ b
      · rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hb, ha⟩)] at le
        have pos : 0 < (b \ a).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hb, ha⟩⟩
        simp [miss, ha, hb]; omega
      · simp [miss, ha, hb]; omega

theorem simulate_subset {k : ℕ} {a b : Finset α} {xs : List α} {n : ℕ}
    (r : Run k b xs n) (h : b ⊆ a) : ∃ c, Run k a xs c ∧ c ≤ n := by
  simpa [Finset.sdiff_eq_empty_iff_subset.mpr h] using simulate r a

theorem exchange {k : ℕ} {xs : List α} {n : ℕ} {b : Finset α}
    (r : Run k b xs n) (p q : α) (hp : p ∉ b) (hq : q ∈ b)
    (early : next p xs ≤ next q xs) :
    ∃ c, Run k (insert p (b.erase q)) xs c ∧ c ≤ n := by
  induction r with
  | nil => exact ⟨0, .nil, Nat.le_refl _⟩
  | @cons t x b xs n st cap run ih =>
    let a := insert p (b.erase q)
    have pq : p ≠ q := fun e => hp (e.symm ▸ hq)
    by_cases ep : x = p
    · subst x
      let u := t ∩ a
      have ua : u ⊆ a := Finset.inter_subset_right
      have hcap : u.card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans cap
      obtain ⟨c, rc, bound⟩ := simulate run u
      have one : (t \ u).card ≤ 1 := by
        have sub : t \ u ⊆ {q} := by
          intro y hy
          obtain ⟨yt, yu⟩ := Finset.mem_sdiff.mp hy
          have ya : y ∉ a := fun h => yu (Finset.mem_inter.mpr ⟨yt, h⟩)
          have hyq : y = q := by
            by_contra ne
            apply ya
            rcases Finset.mem_insert.mp (st yt) with h | h
            · exact Finset.mem_insert.mpr (.inl h)
            · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨ne,h⟩))
          simpa using hyq
        simpa using Finset.card_le_card sub
      refine ⟨miss a p + c, .cons (ua.trans (Finset.subset_insert _ _)) hcap rc, ?_⟩
      simp [miss, a, hp]
      omega
    · have eq : x ≠ q := by
        intro e
        subst x
        simp [next, pq] at early
      have es : next p xs ≤ next q xs := by simpa [next, Ne.symm ep, Ne.symm eq] using early
      have mx : miss a x = miss b x := by simp [miss, a, ep, eq]
      have pt : p ∉ t := fun ht => (Finset.mem_insert.mp (st ht)).elim (Ne.symm ep) hp
      have kept : t.erase q ⊆ insert x a := by
        intro y hy
        obtain ⟨yn, yt⟩ := Finset.mem_erase.mp hy
        rcases Finset.mem_insert.mp (st yt) with h | h
        · exact Finset.mem_insert.mpr (.inl h)
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨yn,h⟩))))
      by_cases qt : q ∈ t
      · obtain ⟨c, rc, hc⟩ := ih pt qt es
        have hc' : (insert p (t.erase q)).card ≤ k := by
          rw [Finset.card_insert_of_not_mem (fun h => pt (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem qt]
          have pos : 0 < t.card := Finset.card_pos.mpr ⟨q,qt⟩
          omega
        have sub : insert p (t.erase q) ⊆ insert x a := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert_self _ _))
          · exact kept hy
        exact ⟨_, .cons sub hc' rc, by change miss a x + c ≤ _; omega⟩
      · have sub : t ⊆ insert x a := fun y hy =>
          kept (Finset.mem_erase.mpr ⟨fun e => qt (e ▸ hy),hy⟩)
        exact ⟨_, .cons sub cap run, by change miss a x + n ≤ _; omega⟩

theorem plan_optimal {k : ℕ} {s : List α} {xs : List α} {n : ℕ}
    (hs : s.toFinset.card ≤ k) (run : Run k s.toFinset xs n) :
    (plan k s xs).2 ≤ n := by
  induction xs generalizing s n with
  | nil => cases run; simp [plan]
  | cons x xs ih =>
    cases run with
    | @cons t _ _ _ n st cap run =>
      let a := (x :: s).dedup
      have nd : a.Nodup := List.nodup_dedup _
      have ea : a.toFinset = insert x s.toFinset := by ext y; simp [a]
      have ca : a.toFinset.card = a.length := List.toFinset_card_of_nodup nd
      by_cases h : a.length ≤ k
      · have hcap : a.toFinset.card ≤ k := ca ▸ h
        obtain ⟨c,rc,hc⟩ := simulate_subset run (ea ▸ st)
        have le := ih hcap rc
        simp only [plan, if_pos (show (x :: s).dedup.length ≤ k from h)]
        change miss s.toFinset x + (plan k a xs).2 ≤ _
        omega
      · let q := furthest xs x s
        let g := a.filter fun y => y != q
        have eg : g.toFinset = a.toFinset.erase q := by ext y; simp [g,and_comm]
        have qm : q ∈ a.toFinset := by simpa [a,q] using (furthest_spec xs x s).1
        have hcap : g.toFinset.card ≤ k := by
          have b := Finset.card_insert_le (s := s.toFinset) (a := x)
          rw [← ea, ca] at b
          rw [eg, Finset.card_erase_of_mem qm, ca]
          omega
        have better : ∃ c, Run k g.toFinset xs c ∧ c ≤ n := by
          by_cases qt : q ∈ t
          · have missing : ∃ p ∈ a.toFinset, p ∉ t := by
              classical
              by_contra! hsub
              have le := (Finset.card_le_card (show a.toFinset ⊆ t from hsub)).trans cap
              exact h (ca ▸ le)
            obtain ⟨p,pa,pt⟩ := missing
            have early := (furthest_spec xs x s).2 p (by simpa [a] using pa)
            obtain ⟨c,rc,hc⟩ := exchange run p q pt qt early
            have sub : insert p (t.erase q) ⊆ g.toFinset := by
              rw [eg]
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact Finset.mem_erase.mpr ⟨fun e => pt (e.symm ▸ qt),pa⟩
              · obtain ⟨ne,yt⟩ := Finset.mem_erase.mp hy
                exact Finset.mem_erase.mpr ⟨ne,ea ▸ st yt⟩
            obtain ⟨d,rd,hd⟩ := simulate_subset rc sub
            exact ⟨d,rd,hd.trans hc⟩
          · exact simulate_subset run (by
              rw [eg]
              intro y hy
              exact Finset.mem_erase.mpr ⟨fun e => qt (e ▸ hy), ea ▸ st hy⟩)
        obtain ⟨c,rc,hc⟩ := better
        have le := ih hcap rc
        simp only [plan, if_neg (show ¬ (x :: s).dedup.length ≤ k from h)]
        change miss s.toFinset x + (plan k g xs).2 ≤ _
        omega

end CLRS.Greedy.Caching
