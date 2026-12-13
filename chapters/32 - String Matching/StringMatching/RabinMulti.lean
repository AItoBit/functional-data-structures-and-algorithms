import StringMatching.RabinKarp
import Mathlib.Data.List.Dedup

namespace CLRS.StringMatching.RabinKarp

section Ring
variable {α R : Type} [CommRing R] (radix : R) (digit : α → R)

/-- An alignment stores its hash and its suffix pointer. A single rolling pass
can supply all patterns of a fixed length without recomputing text hashes. -/
def windows (highWeight : R) :
    ℕ → ℕ → R → List α → List α → List (ℕ × R × List α)
  | 0, _, _, _, _ => []
  | fuel+1, s, h, outgoing, incoming =>
    (s,h,outgoing) :: match outgoing, incoming with
      | a::out, b::inc =>
        windows highWeight fuel (s+1) (slide radix digit highWeight h a b) out inc
      | _, _ => []

theorem windows_spec (m fuel s : ℕ) (hm : 0 < m)
    (outgoing incoming : List α) (h : outgoing.drop m = incoming)
    (enough : m + fuel ≤ outgoing.length+1) (i : ℕ) (v : R) (suffix : List α) :
    (i,v,suffix) ∈ windows radix digit (radix^(m-1)) fuel s
      (hash radix digit (outgoing.take m)) outgoing incoming ↔
      ∃ offset < fuel, i = s+offset ∧ suffix = outgoing.drop offset ∧ v = hash radix digit (suffix.take m) := by
  induction fuel generalizing s outgoing incoming with
  | zero => simp [windows]
  | succ fuel ih =>
    cases outgoing with
    | nil => simp at enough; omega
    | cons a out =>
      have len : m-1+1 = m := by omega
      have dropEq : out.drop (m-1) = incoming := by
        rw [← List.drop_succ_cons (a:=a), len]
        exact h
      cases incoming with
      | nil =>
        have e := congrArg List.length dropEq
        simp at e
        simp only [List.length_cons] at enough
        have ef : fuel = 0 := by omega
        subst fuel
        simp only [windows,List.mem_singleton,Prod.mk.injEq]
        constructor
        · rintro ⟨eq,rfl,rfl⟩
          exact ⟨0,by omega,by simpa using eq,rfl,rfl⟩
        · rintro ⟨off,hlt,eq,rfl,ok⟩
          have e : off = 0 := by omega
          subst off
          exact ⟨by simpa using eq,by simpa using ok,rfl⟩
      | cons b inc =>
        have roll := slide_correct radix digit (m-1) (a:=a) dropEq
        rw [len] at roll
        have hi : out.drop m = inc := by
          rw [← len,List.drop_add_one_eq_tail_drop,dropEq]
          rfl
        simp only [windows,List.mem_cons,Prod.mk.injEq,roll]
        rw [ih (s+1) out inc hi (by simp only [List.length_cons] at enough; omega)]
        constructor
        · rintro (⟨eq,rfl,rfl⟩ | ⟨o,ho,eq,ok,hv⟩)
          · exact ⟨0,by omega,by simpa using eq,rfl,rfl⟩
          · exact ⟨o+1,by omega,by omega,by simpa using ok,hv⟩
        · rintro ⟨o,ho,eq,ok,hv⟩
          cases o with
          | zero =>
            change suffix = a::out at ok
            subst suffix
            exact Or.inl ⟨by simpa using eq,hv,rfl⟩
          | succ o => exact Or.inr ⟨o,by omega,by omega,by simpa using ok,hv⟩

def rowWindows (m : ℕ) (t : List α) : List (ℕ × R × List α) :=
  if m = 0 then (List.range (t.length+1)).map fun i => (i,0,t.drop i)
  else if m ≤ t.length then
    windows radix digit (radix^(m-1)) (t.length-m+1) 0 (hash radix digit (t.take m)) t (t.drop m)
  else []

theorem rowWindows_spec (m : ℕ) (t : List α) (i : ℕ) (v : R) (suffix : List α) :
    (i,v,suffix) ∈ rowWindows radix digit m t ↔
      i + m ≤ t.length ∧ suffix = t.drop i ∧ v = hash radix digit (suffix.take m) := by
  by_cases z : m=0
  · subst m
    simp only [rowWindows,ite_true,List.mem_map,List.mem_range,Prod.mk.injEq,add_zero,List.take_zero]
    have ze : hash radix digit [] = 0 := rfl
    rw [ze]
    constructor
    · rintro ⟨i,hi,rfl,rfl,rfl⟩
      exact ⟨by omega,rfl,rfl⟩
    · rintro ⟨b,rfl,rfl⟩
      exact ⟨_,by omega,rfl,rfl,rfl⟩
  · have hm : 0 < m := by omega
    by_cases h : m ≤ t.length
    · simp only [rowWindows,if_neg z,if_pos h]
      rw [windows_spec radix digit m (t.length-m+1) 0 hm t _ rfl (by omega)]
      constructor
      · rintro ⟨k,hk,eq,hf,hv⟩
        simp only [Nat.zero_add] at eq
        subst i
        exact ⟨by omega,hf,hv⟩
      · rintro ⟨b,rfl,hv⟩
        exact ⟨i,by omega,by simp,rfl,hv⟩
    · simp only [rowWindows,if_neg z,if_neg h,List.not_mem_nil,false_iff]
      omega

theorem windows_index (m fuel s : ℕ) (hm : 0 < m)
    (outgoing incoming : List α) (h : outgoing.drop m = incoming)
    (enough : m + fuel ≤ outgoing.length+1) (i : ℕ) (hi : i < fuel) :
    (windows radix digit (radix^(m-1)) fuel s (hash radix digit (outgoing.take m))
      outgoing incoming)[i]? =
      some (s+i,hash radix digit ((outgoing.drop i).take m),outgoing.drop i) := by
  induction fuel generalizing s outgoing incoming i with
  | zero => omega
  | succ fuel ih =>
    cases i with
    | zero => simp [windows]
    | succ i =>
      cases outgoing with
      | nil => simp at enough; omega
      | cons a out =>
        have len : m-1+1 = m := by omega
        have dropEq : out.drop (m-1) = incoming := by
          rw [← List.drop_succ_cons (a:=a), len]
          exact h
        cases incoming with
        | nil =>
          have e := congrArg List.length dropEq
          simp at e
          simp only [List.length_cons] at enough
          omega
        | cons b inc =>
          have roll := slide_correct radix digit (m-1) (a:=a) dropEq
          rw [len] at roll
          have hd : out.drop m = inc := by
            rw [← len,List.drop_add_one_eq_tail_drop,dropEq]
            rfl
          simp only [windows,List.getElem?_cons_succ,List.drop_succ_cons,roll]
          rw [ih (s+1) out inc hd (by simp only [List.length_cons] at enough; omega) i (by omega)]
          rw [Nat.add_right_comm s 1 i,Nat.add_assoc]

theorem rowWindows_index (m : ℕ) (t : List α) (i : ℕ) (hi : i+m ≤ t.length) :
    (rowWindows radix digit m t)[i]? = some (i,hash radix digit ((t.drop i).take m),t.drop i) := by
  by_cases z : m=0
  · subst m
    have le : i < t.length+1 := by omega
    have get : (List.range (t.length+1))[i]? = some i := by
      simp [List.getElem?_eq_getElem,le]
    have ze : hash radix digit [] = 0 := rfl
    simp [rowWindows,get,ze]
  · have fit : m ≤ t.length := by omega
    simp only [rowWindows,if_neg z,if_pos fit]
    simpa only [Nat.zero_add] using
      windows_index radix digit m (t.length-m+1) 0 (by omega) t _ rfl (by omega) i (by omega)

end Ring

section Match
variable {α R : Type} [CommRing R] [DecidableEq α] [DecidableEq R]
variable (radix : R) (digit : α → R)

/-- Cache pattern hashes and run one rolling pass for the length class m.
This version uses a linear list to dispatch equal-hash patterns. -/
def groupMatches (m : ℕ) (patterns : List (List α)) (t : List α) : List (List α × ℕ) :=
  let targets := (patterns.filter fun p => p.length = m).map fun p => (p,hash radix digit p)
  (rowWindows radix digit m t).flatMap fun (s,h,suffix) =>
    (targets.filter fun (p,target) => h = target && (prefixCheck p suffix).1).map fun (p,_) => (p,s)

theorem groupMatches_correct (m : ℕ) (patterns : List (List α)) (t p : List α) (s : ℕ) :
    (p,s) ∈ groupMatches radix digit m patterns t ↔
      p ∈ patterns ∧ p.length = m ∧ MatchAt p t s := by
  unfold groupMatches
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨i,v,suffix⟩,hw,⟨q,hq⟩,⟨⟨p',hp,hp'⟩,ht⟩,eq⟩
    simp only [Prod.mk.injEq] at hp' eq
    obtain ⟨rfl,rfl⟩ := hp'
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨hin,hsuf,hv⟩ := (rowWindows_spec radix digit m t i v suffix).mp hw
    obtain ⟨hp0,hm⟩ := hp
    simp only [decide_eq_true_eq,Bool.and_eq_true] at ht hm
    exact ⟨hp0,hm,by
      subst suffix
      exact ⟨by omega,(prefixCheck_spec _ _).mp ht.2⟩⟩
  · rintro ⟨hp,hm,occ⟩
    refine ⟨(s,hash radix digit p,t.drop s),?_,(p,hash radix digit p),?_,rfl⟩
    · apply (rowWindows_spec radix digit m t _ _ _).mpr
      exact ⟨by have := occ.fits; omega,rfl,by rw [← hm,occ.2]⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨p,⟨hp,by simpa using hm⟩,rfl⟩,by simp,(prefixCheck_spec _ _).mpr occ.2⟩

/-- Only one pass per distinct length, with common text hashes within each pass. -/
def manyMatches (patterns : List (List α)) (t : List α) : List (List α × ℕ) :=
  (patterns.map List.length).dedup.flatMap fun m => groupMatches radix digit m patterns t

theorem manyMatches_correct (patterns : List (List α)) (t p : List α) (s : ℕ) :
    (p,s) ∈ manyMatches radix digit patterns t ↔ p ∈ patterns ∧ MatchAt p t s := by
  simp only [manyMatches,List.mem_flatMap,List.mem_dedup,groupMatches_correct,List.mem_map]
  constructor
  · rintro ⟨_,_,hp,_,hm⟩
    exact ⟨hp,hm⟩
  · rintro ⟨hp,hm⟩
    exact ⟨p.length,⟨p,hp,rfl⟩,hp,rfl,hm⟩

end Match
end CLRS.StringMatching.RabinKarp
