import Heap.Merge
import Heap.SortCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Basic

namespace CLRS.Heap.Merge
open Queue CLRS.Heap.Sort Finset
abbrev Present (_A : ℕ → Entry) (n i : ℕ) := 1 ≤ i ∧ i ≤ n

def UniqueSource (A : ℕ → Entry) (n : ℕ) :=
  ∀ i j, Present A n i → Present A n j → source (A i) = source (A j) → i = j

theorem inverse_fixes {σ : Equiv.Perm ℕ} {n : ℕ}
    (h : ∀ i, n < i ∨ i = 0 → σ i = i) (j : ℕ) (hj : n < j ∨ j = 0) :
    σ.symm j = j := by apply σ.injective; rw [σ.apply_symm_apply,h j hj]

theorem transport {A B : ℕ → Entry} {n : ℕ}
    (h : Permutes n A B) (P : Entry → Prop) :
    (∀ i, Present B n i → P (B i)) ↔ ∀ i, Present A n i → P (A i) := by
  obtain ⟨σ,e,f⟩ := h
  constructor
  · intro l i hi
    have q := inverse_fixes f
    simpa [e] using l (σ.symm i) ⟨index_pos q hi.1,index_le q hi.2⟩
  · intro l i hi
    simpa [e] using l (σ i) ⟨index_pos f hi.1,index_le f hi.2⟩

theorem exists_transport {A B : ℕ → Entry} {n : ℕ}
    (h : Permutes n A B) (P : Entry → Prop) :
    (∃ i, 1 ≤ i ∧ i ≤ n ∧ P (B i)) ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ P (A i) := by
  obtain ⟨σ,e,f⟩ := h
  constructor
  · rintro ⟨i,p,q,l⟩
    exact ⟨σ i,index_pos f p,index_le f q,by simpa [e] using l⟩
  · rintro ⟨i,p,q,l⟩
    have g := inverse_fixes f
    exact ⟨σ.symm i,index_pos g p,index_le g q,by simp [e,l]⟩

theorem unique_transport {A B : ℕ → Entry} {n : ℕ}
    (h : Permutes n A B) (H : UniqueSource A n) : UniqueSource B n := by
  obtain ⟨σ,e,f⟩ := h
  intro i j hi hj he
  apply σ.injective
  exact H _ _ ⟨index_pos f hi.1,index_le f hi.2⟩
    ⟨index_pos f hj.1,index_le f hj.2⟩ (by simpa [e] using he)

theorem insert_front {S : Streams} {A : ℕ → Entry} {n k j x : ℕ}
    (F : Front S A n k) (U : UniqueSource A n)
    (hj : j < k) (empty : S j = []) :
    let T : Streams := fun i => if i = j then x :: S i else S i
    let B := @insert (OrderDual Entry) _ A n (entry x j)
    Front T B (n+1) k ∧ UniqueSource B (n+1) := by
  dsimp only
  obtain ⟨σ,e,f⟩ := @rise_perm (OrderDual Entry) _ A (n+1) (n+1) (entry x j) le_rfl
  let V := put A (n+1) (entry x j)
  let B := @insert (OrderDual Entry) _ A n (entry x j)
  have p : Permutes (n+1) V B := ⟨σ,e,f⟩
  have no (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : source (A i) ≠ j := by
    intro q
    have a := (F.1 i hi hin).2
    rw [q,empty] at a
    cases a
  refine ⟨⟨?_,?_⟩,unique_transport p ?_⟩
  · intro l hl hln
    refine (transport p (fun e => source e < k ∧ ((if source e = j then x :: S (source e) else S (source e))).head? = some (key e))).mpr ?_ l ⟨hl,hln⟩
    intro i hi
    by_cases h : i = n+1
    · simp [V,put,h,source,entry,key,hj]
    · have h' : i ≤ n := by have := hi.2; omega
      simpa [V,put,h,no _ hi.1 h'] using F.1 _ hi.1 h'
  · intro i hi y hy
    apply (exists_transport p (fun e => e = entry y i)).mpr
    by_cases h : i = j
    · subst i
      simp at hy
      exact ⟨n+1,by omega,le_rfl,by simp [V,put,hy]⟩
    · simp only [if_neg h] at hy
      obtain ⟨l,a,b,c⟩ := F.2 i hi y hy
      exact ⟨l,a,by omega,by simpa [V,put,show l ≠ n+1 by omega] using c⟩
  · intro i l hi hl h
    have a := hi.2
    have b := hl.2
    by_cases ei : i = n+1 <;> by_cases el : l = n+1
    · omega
    · simp [V,put,ei,el,source,entry] at h
      exact False.elim (no _ hl.1 (by omega) (by simpa [source] using h.symm))
    · simp [V,put,ei,el,source,entry] at h
      exact False.elim (no _ hi.1 (by omega) (by simpa [source] using h))
    · exact U _ _ ⟨hi.1,by omega⟩ ⟨hl.1,by omega⟩ (by simpa [V,put,ei,el] using h)


theorem extract_front {S : Streams} {A : ℕ → Entry} {n k : ℕ}
    (F : Front S A n k) (U : UniqueSource A n) (hn : 0 < n) :
    ∃ B, @extract (OrderDual Entry) _ A n = some (A 1,B) ∧
      (let T : Streams := fun i => if i = source (A 1) then [] else S i
       Front T B (n-1) k ∧ UniqueSource B (n-1)) := by
  obtain ⟨B,h,σ,last,e,f⟩ := @extract_perm (OrderDual Entry) _ A n hn
  refine ⟨B,h,?_⟩
  have move (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n-1) :
      1 ≤ σ i ∧ σ i ≤ n ∧ σ i ≠ 1 :=
    ⟨index_pos f hi,index_le f (by omega),fun q => by have := σ.injective (q.trans last.symm); omega⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi hin
    obtain ⟨a,b,c⟩ := move i hi hin
    rw [e i hi (by omega)]
    have ne : source (A (σ i)) ≠ source (A 1) :=
      fun q => c (U _ _ ⟨a,b⟩ ⟨le_rfl,hn⟩ q)
    simpa [ne] using F.1 _ a b
  · intro j hj x hx
    by_cases hjne : j = source (A 1)
    · simp [hjne] at hx
    simp only [if_neg hjne] at hx
    obtain ⟨i,hi,hin,he⟩ := F.2 j hj x hx
    have ne : i ≠ 1 := by
      intro q
      subst i
      exact hjne (by simp [he,source,entry])
    let l := σ.symm i
    have g := inverse_fixes f
    have lp : 1 ≤ l := index_pos g hi
    have ln : l ≤ n := index_le g hin
    have lne : l ≠ n := by
      intro q
      apply ne
      rw [← last,← q, σ.apply_symm_apply]
    exact ⟨l,lp,by omega,by rw [e l lp (by omega)]; simpa [l] using he⟩
  · intro i j hi hj he
    obtain ⟨a,b,_⟩ := move i hi.1 hi.2
    obtain ⟨c,d,_⟩ := move j hj.1 hj.2
    apply σ.injective
    have ia : i < n := by have := hi.2; omega
    have ja : j < n := by have := hj.2; omega
    rw [e i hi.1 ia,e j hj.1 ja] at he
    exact U _ _ ⟨a,b⟩ ⟨c,d⟩ he

def truncate (S : Streams) (k : ℕ) : Streams := fun i => if i < k then S i else []

theorem seed_front (S : Streams) (k : ℕ) :
    Front (truncate S k) (seed S k).2 (seed S k).1 k ∧
      UniqueSource (seed S k).2 (seed S k).1 := by
  induction k with
  | zero =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i a b
      change i ≤ 0 at b
      omega
    · intro j hj
      omega
    · intro i j a b
      exact False.elim (by have c := a.1; have d := a.2; change i ≤ 0 at d; omega)
  | succ k ih =>
    let A := (seed S k).2
    let n := (seed S k).1
    let T := truncate S k
    have E : T k = [] := by simp [T,truncate]
    have F : Front T A n (k+1) := by
      refine ⟨fun i a b => ⟨(ih.1.1 i a b).1.trans (Nat.lt_succ_self _), (ih.1.1 i a b).2⟩,?_⟩
      intro j hj y hy
      by_cases h : j < k
      · exact ih.1.2 j h y hy
      · simp [T,truncate,h] at hy
    rw [seed]
    cases hs : S k with
    | nil =>
      have t : truncate S (k+1) = T := by
        funext i
        by_cases q : i = k
        · subst i; simp [T,truncate,hs]
        · by_cases r : i < k
          · simp [T,truncate,r,show i < k+1 by omega]
          · simp [T,truncate,r,show ¬i < k+1 by omega]
      simpa only [t] using And.intro F ih.2
    | cons x xs =>
      have I := insert_front F ih.2 (Nat.lt_succ_self k) E (x:=x)
      -- Only the head matters to the frontier invariant.
      have same (i : ℕ) : (truncate S (k+1) i).head? =
          (if i = k then x :: T i else T i).head? := by
        by_cases eq : i = k
        · subst i; simp [truncate,hs]
        · by_cases r : i < k
          · simp [truncate,T,eq,r,show i < k+1 by omega]
          · simp [truncate,T,eq,r,show ¬i < k+1 by omega]
      exact ⟨⟨fun i hi hn => ⟨(I.1.1 i hi hn).1, (same _).trans (I.1.1 i hi hn).2⟩,
        fun i hi y hy => I.1.2 i hi y ((same _).symm.trans hy)⟩,I.2⟩


theorem front_heads {S T : Streams} {A : ℕ → Entry} {n k : ℕ}
    (F : Front S A n k) (h : ∀ i, (T i).head? = (S i).head?) : Front T A n k :=
  ⟨fun i a b => ⟨(F.1 i a b).1,(h _).trans (F.1 i a b).2⟩,
   fun i a x b => F.2 i a x ((h _).symm.trans b)⟩

theorem step_front {S : Streams} {A : ℕ → Entry} {n k : ℕ}
    (F : Front S A n k) (U : UniqueSource A n) (hn : 0 < n) :
    ∃ B m, step S A n = some (key (A 1), advance S (source (A 1)), B,m) ∧
      Front (advance S (source (A 1))) B m k ∧ UniqueSource B m := by
  obtain ⟨C,hC,FC,UC⟩ := extract_front F U hn
  let j := source (A 1)
  let T := advance S j
  let Z : Streams := fun i => if i = j then [] else S i
  have zh : Z j = [] := by simp [Z]
  have jk : j < k := (F.1 1 le_rfl hn).1
  cases hs : T j with
  | nil =>
    have he (i : ℕ) : (T i).head? = (Z i).head? := by
      by_cases e : i = j
      · subst i; simp [hs,zh]
      · simp [T,Z,advance,e]
    refine ⟨C,n-1,?_,front_heads FC he,UC⟩
    unfold step
    rw [hC]
    change some (match T j with | [] => _ | y::_ => _) = _
    rw [hs]
  | cons y ys =>
    have I := insert_front FC UC jk zh (x:=y)
    have he (i : ℕ) : (T i).head? =
        (if i = j then y :: Z i else Z i).head? := by
      by_cases e : i = j
      · subst i; simp [hs]
      · simp [T,Z,advance,e]
    refine ⟨@insert (OrderDual Entry) _ C (n-1) (entry y j),n,?_,?_,?_⟩
    · unfold step
      rw [hC]
      change some (match T j with | [] => _ | y::_ => _) = _
      rw [hs]
    · have h := front_heads I.1 he
      simpa only [Nat.sub_add_cancel hn] using h
    · simpa only [Nat.sub_add_cancel hn] using I.2

def contents (S : Streams) (k : ℕ) : Multiset ℕ :=
  ∑ i ∈ range k, (S i : Multiset ℕ)

theorem contents_mem {S : Streams} {k x : ℕ} :
    x ∈ contents S k ↔ ∃ j < k, x ∈ S j := by
  induction k with
  | zero => simp [contents]
  | succ k ih =>
    rw [contents,sum_range_succ,Multiset.mem_add,← contents,ih]
    simp only [Multiset.mem_coe]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases he : j = k
      · exact Or.inr (he ▸ h)
      · exact Or.inl ⟨j,by omega,h⟩

theorem contents_step {S : Streams} {k j x : ℕ} (hj : j < k)
    (h : (S j).head? = some x) :
    contents S k = x ::ₘ contents (advance S j) k := by
  have mem : j ∈ range k := mem_range.mpr hj
  unfold contents
  rw [← sum_erase_add _ _ mem, ← sum_erase_add _ _ mem]
  have eq : (∑ i ∈ (range k).erase j, (advance S j i : Multiset ℕ)) =
      ∑ i ∈ (range k).erase j, (S i : Multiset ℕ) := by
    apply sum_congr rfl
    intro i hi
    simp [advance,(mem_erase.mp hi).1]
  rw [eq]
  cases hs : S j with
  | nil => simp [hs] at h
  | cons y ys =>
    have e : y = x := by simpa [hs] using h
    subst y
    rw [show advance S j j = ys by simp [advance,hs]]
    change _ + (x ::ₘ (ys : Multiset ℕ)) = _
    rw [Multiset.add_cons]

theorem sorted_advance {S : Streams} (h : ∀ i, (S i).Pairwise (· ≤ ·)) (j : ℕ) :
    ∀ i, (advance S j i).Pairwise (· ≤ ·) := by
  intro i
  by_cases e : i = j
  · subst i
    simpa [advance] using (h j).tail
  · simpa [advance,e] using h i

theorem drain_correct {S : Streams} {A : ℕ → Entry} {n k f : ℕ}
    (F : Front S A n k) (U : UniqueSource A n) (H : MinHeap A n)
    (sorted : ∀ i, (S i).Pairwise (· ≤ ·)) (fuel : (contents S k).card ≤ f) :
    (drain f S A n).Pairwise (· ≤ ·) ∧
    (drain f S A n : Multiset ℕ) = contents S k := by
  induction f generalizing S A n with
  | zero =>
    have h : contents S k = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    simp [drain,h]
  | succ f ih =>
    by_cases hn : n = 0
    · have Z : contents S k = 0 := by
        apply Multiset.eq_zero_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨j,hj,hx⟩ := contents_mem.mp hx
        cases hs : S j with
        | nil => simp [hs] at hx
        | cons y ys =>
          obtain ⟨i,a,b,_⟩ := F.2 j hj y (by simp [hs])
          omega
      simp [drain,step,extract,hn,Z]
    obtain ⟨j,h,lo⟩ := frontier_min H F (by omega) sorted
    obtain ⟨B,m,e,FB,UB⟩ := step_front F U (by omega)
    have HB := (step_bound H e).1
    have cs := contents_step j h
    have ff : (contents (advance S (source (A 1))) k).card ≤ f := by
      rw [cs,Multiset.card_cons] at fuel
      omega
    obtain ⟨ord,eq⟩ := ih FB UB HB (sorted_advance sorted _) ff
    rw [drain,e]
    refine ⟨List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩
    · intro x hx
      have hh : x ∈ contents (advance S (source (A 1))) k := by
        rw [← eq]
        exact hx
      obtain ⟨i,hi,hh⟩ := contents_mem.mp hh
      apply lo i hi x
      by_cases q : i = source (A 1)
      · exact List.mem_of_mem_tail (by simpa [advance,q] using hh)
      · simpa [advance,q] using hh
    · change (key (A 1)) ::ₘ (drain f _ B m : Multiset ℕ) = _
      rw [eq,cs]


theorem contents_list (xs : List (List ℕ)) :
    contents (fun i => (xs[i]?).getD []) xs.length = (xs.flatten : Multiset ℕ) := by
  induction xs with
  | nil => simp [contents]
  | cons x xs ih =>
    rw [contents,List.length_cons,sum_range_succ']
    change (∑ i ∈ range xs.length, ((xs[i]?).getD [] : Multiset ℕ)) + (x : Multiset ℕ) = _
    rw [← contents,ih]
    simp [add_comm]

/-- The actual k-way heap program returns an ordered permutation of the
concatenation, preserving all duplicate keys. -/
theorem run_correct (xs : List (List ℕ)) (sorted : ∀ l ∈ xs, l.Pairwise (· ≤ ·)) :
    (run xs).Pairwise (· ≤ ·) ∧ (run xs).Perm xs.flatten := by
  let S : Streams := fun i => (xs[i]?).getD []
  obtain ⟨F,U⟩ := seed_front S xs.length
  have E : truncate S xs.length = S := by
    funext i
    by_cases h : i < xs.length
    · simp [truncate,h]
    · simp [truncate,S,h,List.getElem?_eq_none (by omega : xs.length ≤ i)]
  rw [E] at F
  have P (i : ℕ) : (S i).Pairwise (· ≤ ·) := by
    by_cases h : i < xs.length
    · simpa [S,List.getElem?_eq_getElem h] using sorted xs[i] (List.getElem_mem h)
    · simp [S,List.getElem?_eq_none (by omega : xs.length ≤ i)]
  have C : contents S xs.length = (xs.flatten : Multiset ℕ) := contents_list xs
  have fuel : (contents S xs.length).card ≤ (xs.map List.length).sum := by
    rw [C,Multiset.coe_card,List.length_flatten]
  obtain ⟨a,b⟩ := drain_correct F U (seed_bounds S xs.length).1 P fuel
  refine ⟨a,?_⟩
  rw [C] at b
  exact Multiset.coe_eq_coe.mp b

end CLRS.Heap.Merge
