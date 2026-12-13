import VEB.YFastBuckets
import VEB.YFastNeighbors

namespace CLRS.VEB.YFast

def reps (bs : List Bucket) : List ℕ := bs.map Bucket.representative

def bucketAt (bs : List Bucket) (representative : ℕ) : Option Bucket :=
  bs.find? fun b => b.representative == representative

def repGE (width x : ℕ) (bs : List Bucket) : Option ℕ :=
  if present width x (reps bs) width then some x else (neighbors width x (reps bs)).2

/-- All keys of a group are at most its representative, and all keys in
every later group strictly exceed that representative. -/
def Separated : List Bucket → Prop
  | [] => True
  | b::bs =>
    (∀ k ∈ b.keys.toList, k ≤ b.representative) ∧
    (∀ c ∈ bs, ∀ k ∈ c.keys.toList, b.representative < k) ∧ Separated bs

def minKey (bs : List Bucket) : Option ℕ := bs.head?.bind bucketMin
def maxKey (bs : List Bucket) : Option ℕ := bs.getLast?.bind bucketMax

def member (width x : ℕ) (bs : List Bucket) : Bool :=
  ((repGE width x bs).bind (bucketAt bs)).any (fun b => bucketMember b x)

def predecessor (width x : ℕ) (bs : List Bucket) : Option ℕ :=
  match repGE width x bs with
  | none => maxKey bs
  | some r =>
    match (bucketAt bs r).bind (fun b => bucketPred b x) with
    | some y => some y
    | none => ((neighbors width r (reps bs)).1.bind (bucketAt bs)).bind bucketMax

def successor (width x : ℕ) (bs : List Bucket) : Option ℕ := do
  let r ← (neighbors width x (reps bs)).2
  match (bucketAt bs r).bind (fun b => bucketSucc b x) with
  | some y => some y
  | none => ((neighbors width r (reps bs)).2.bind (bucketAt bs)).bind bucketMin

/-- The selected representative is the least representative no smaller
than the query. The ordering relation talks about representative values,
including ones which are absent from the stored keys. -/
theorem repGE_spec (width x : ℕ) (bs : List Bucket)
    (xb : x < 2^width) (rb : ∀ r ∈ reps bs, r < 2^width) :
    match repGE width x bs with
    | none => ∀ r ∈ reps bs, r < x
    | some r => r ∈ reps bs ∧ x ≤ r ∧ ∀ s ∈ reps bs, x ≤ s → r ≤ s := by
  by_cases h : present width x (reps bs) width = true
  · have mx := (full_prefix_correct _ _ _).mp h
    simpa [repGE,h] using mx
  · have nx : x ∉ reps bs := fun m => h ((full_prefix_correct _ _ _).mpr m)
    have sx : ∀ s ∈ reps bs, x ≤ s → x < s := by
      intro s hs le
      exact Nat.lt_of_le_of_ne le (fun eq => nx (eq.symm ▸ hs))
    rw [repGE,if_neg h,neighbors_correct _ _ _ xb rb]
    simp only [Prod.snd]
    unfold strictSucc
    cases t : ((reps bs).filter (fun k => decide (x < k))).min? with
    | none =>
      have t := List.min?_eq_none_iff.mp t
      intro s hs
      apply Nat.lt_of_not_ge
      intro le
      have m : s ∈ (reps bs).filter (fun k => decide (x < k)) :=
        List.mem_filter.mpr ⟨hs, decide_eq_true (sx s hs le)⟩
      simp [t] at m
    | some s =>
      obtain ⟨hm,least⟩ := List.min?_eq_some_iff'.mp t
      obtain ⟨hm,gt⟩ := List.mem_filter.mp hm
      exact ⟨hm,(of_decide_eq_true gt).le,
        fun r hr le => least r (List.mem_filter.mpr ⟨hr,decide_eq_true (sx r hr le)⟩)⟩

/-- Under the usual perfect-dictionary lookup cost, a prefix search and
two bucket searches use O(log w) probes. Bucket sizes are at most 8*w. -/
theorem query_probe_bound (w a b : ℕ) (pos : 0 < w) (ha : a ≤ 8*w) (hb : b ≤ 8*w) :
    Nat.log 2 (w+1)+1 + (Nat.log 2 a+1) + (Nat.log 2 b+1) ≤
      3*Nat.log 2 (w+1) + 9 := by
  have l : Nat.log 2 w ≤ Nat.log 2 (w+1) := Nat.log_mono_right (Nat.le_succ w)
  have f : Nat.log 2 (8*w) = Nat.log 2 w + 3 := by
    rw [show 8*w = w*2*2*2 by omega]
    repeat rw [Nat.log_mul_base (by decide : 1 < 2) (by omega)]
  have la := (Nat.log_mono_right (b := 2) ha).trans_eq f
  have lb := (Nat.log_mono_right (b := 2) hb).trans_eq f
  omega


theorem bucketAt_ge (bs : List Bucket) (x r : ℕ) (sep : Separated bs)
    (ordered : (reps bs).Pairwise (· < ·)) (inrep : r ∈ reps bs) (range : x ≤ r)
    (least : ∀ s ∈ reps bs, x ≤ s → r ≤ s) :
    ∃ b, bucketAt bs r = some b ∧ (x ∈ b.keys.toList ↔ ∃ c ∈ bs, x ∈ c.keys.toList) := by
  induction bs with
  | nil => simp [reps] at inrep
  | cons p ps ih =>
    have ⟨hb,ht,tail⟩ : (∀ k ∈ p.keys.toList, k ≤ p.representative) ∧
        (∀ c ∈ ps, ∀ k ∈ c.keys.toList, p.representative < k) ∧ Separated ps := sep
    change (p.representative :: reps ps).Pairwise (· < ·) at ordered
    change r ∈ p.representative :: reps ps at inrep
    have sort := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp inrep with same | ins
    · subst r
      refine ⟨p,by simp [bucketAt, List.find?_cons], ?_⟩
      constructor
      · exact fun h => ⟨p,by simp,h⟩
      · rintro ⟨q,hq,hx⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hx
        · exact False.elim (Nat.not_lt_of_ge range (ht q hq x hx))
    · have lt := sort.1 r ins
      have px : p.representative < x := by
        apply Nat.lt_of_not_ge
        intro h
        exact Nat.not_lt_of_ge (least _ (by simp [reps]) h) lt
      obtain ⟨b,eq,mem⟩ := ih tail sort.2 ins (fun s hs h =>
        least s (List.mem_cons_of_mem _ hs) h)
      refine ⟨b, ?_, ?_⟩
      · simpa [bucketAt, List.find?_cons, Nat.ne_of_lt lt] using eq
      · rw [mem]
        constructor
        · rintro ⟨c,hc,h⟩
          exact ⟨c,List.mem_cons_of_mem _ hc,h⟩
        · rintro ⟨c,hc,h⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact False.elim (Nat.not_lt_of_ge (hb _ h) px)
          · exact ⟨c,hc,h⟩

theorem key_upper (bs : List Bucket) (sep : Separated bs) :
    ∀ b ∈ bs, ∀ k ∈ b.keys.toList, k ≤ b.representative := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    intro b hb k hk
    obtain ⟨bound,_,tail⟩ := sep
    rcases List.mem_cons.mp hb with rfl | hc
    · exact bound _ hk
    · exact ih tail _ hc _ hk

theorem member_correct (width x : ℕ) (bs : List Bucket) (sep : Separated bs)
    (ordered : (reps bs).Pairwise (· < ·))
    (sorted : ∀ b ∈ bs, arrayIsSorted b.keys)
    (xb : x < 2^width) (rb : ∀ r ∈ reps bs, r < 2^width) :
    member width x bs = true ↔ ∃ b ∈ bs, x ∈ b.keys.toList := by
  have spec := repGE_spec width x bs xb rb
  cases h : repGE width x bs with
  | none =>
    rw [h] at spec
    simp [member,h]
    intro b hb hx
    exact Nat.not_lt_of_ge (key_upper bs sep b hb x (by simpa using hx))
      (spec _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  | some r =>
    rw [h] at spec
    obtain ⟨b,eq,mem⟩ := bucketAt_ge bs x r sep ordered spec.1 spec.2.1 spec.2.2
    have hb : b ∈ bs := List.mem_of_find?_eq_some eq
    simp only [member,h,Option.some_bind,eq,Option.any]
    rw [bucketMember_correct b x (sorted _ hb),← mem]
    simp [List.mem_iff_getElem?]

end CLRS.VEB.YFast
