import StringMatching.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

namespace CLRS.StringMatching.RabinKarp

section Ring
variable {α R : Type} [CommRing R] (radix : R) (digit : α → R)

/-- Horner evaluation reduces within the chosen coefficient ring. -/
def hash (word : List α) : R :=
  word.foldl (fun x c => radix*x + digit c) 0

theorem fold_hash (word : List α) (init : R) :
    word.foldl (fun x c => radix*x + digit c) init = radix^word.length*init + hash radix digit word := by
  induction word generalizing init with
  | nil => simp [hash]
  | cons a word ih =>
    rw [List.foldl_cons,ih]
    have eq : hash radix digit (a::word) = word.foldl (fun x c => radix*x + digit c) (digit a) := by
      simp only [hash,List.foldl_cons,mul_zero,zero_add]
    rw [eq,ih,List.length_cons,pow_succ]
    ring

theorem hash_cons (c : α) (word : List α) :
    hash radix digit (c::word) = radix^word.length*digit c + hash radix digit word := by
  simp only [hash,List.foldl_cons,mul_zero,zero_add]
  exact fold_hash radix digit word (digit c)

theorem hash_snoc (c : α) (word : List α) :
    hash radix digit (word++[c]) = radix*hash radix digit word + digit c := by
  simp [hash,List.foldl_append]

/-- One step of equation (32.2), with highWeight precomputed modulo q. -/
def slide (highWeight old : R) (outgoing incoming : α) : R :=
  radix*(old - highWeight*digit outgoing) + digit incoming

theorem slide_correct (m : ℕ) {a b : α} {outgoing incoming : List α}
    (h : outgoing.drop m = b::incoming) :
    slide radix digit (radix^m) (hash radix digit ((a::outgoing).take (m+1))) a b =
      hash radix digit (outgoing.take (m+1)) := by
  have bound : m ≤ outgoing.length := by
    have e := congrArg List.length h
    simp at e
    omega
  have len : (outgoing.take m).length = m := by simp [Nat.min_eq_left bound]
  have next : outgoing.take (m+1) = outgoing.take m ++ [b] := by
    rw [List.take_add,h]
    rfl
  rw [next,List.take_succ_cons,hash_cons,hash_snoc,len]
  simp [slide]

end Ring

section Match
variable {α R : Type} [CommRing R] [DecidableEq α] [DecidableEq R]
variable (radix : R) (digit : α → R)

/-- The two cursors share the text. The incoming cursor starts m positions
ahead of the outgoing cursor and supplies the next low-order digit. -/
def scan (p : List α) (target highWeight : R) :
    ℕ → ℕ → R → List α → List α → List ℕ
  | 0, _, _, _, _ => []
  | fuel+1, s, h, outgoing, incoming =>
    let hit := if h = target then
      if (prefixCheck p outgoing).1 then [s] else [] else []
    hit ++ match outgoing, incoming with
      | a::out, b::inc =>
          scan p target highWeight fuel (s+1) (slide radix digit highWeight h a b) out inc
      | _, _ => []

def run (p t : List α) : List ℕ :=
  if p.isEmpty then List.range (t.length+1)
  else if p.length ≤ t.length then
    scan radix digit p (hash radix digit p) (radix^(p.length-1)) (t.length-p.length+1) 0
      (hash radix digit (t.take p.length)) t (t.drop p.length)
  else []

theorem scan_spec (p : List α) (hp : 0 < p.length) (fuel s : ℕ)
    (outgoing incoming : List α) (h : outgoing.drop p.length = incoming)
    (enough : p.length + fuel ≤ outgoing.length+1) (i : ℕ) :
    i ∈ scan radix digit p (hash radix digit p) (radix^(p.length-1)) fuel s
      (hash radix digit (outgoing.take p.length)) outgoing incoming ↔
      ∃ offset < fuel, i = s+offset ∧ ((outgoing.drop offset).take p.length = p) := by
  induction fuel generalizing s outgoing incoming with
  | zero => simp [scan]
  | succ fuel ih =>
    have hit :
        i ∈ (if hash radix digit (outgoing.take p.length) = hash radix digit p then
          if (prefixCheck p outgoing).1 then [s] else [] else []) ↔
          i = s ∧ outgoing.take p.length = p := by
      have v := prefixCheck_spec p outgoing
      by_cases eq : outgoing.take p.length = p
      · simp [eq,v.mpr eq]
      · have bad : (prefixCheck p outgoing).1 = false := Bool.eq_false_iff.mpr (fun h => eq (v.mp h))
        simp [eq,bad]
    cases outgoing with
    | nil => simp at enough; omega
    | cons a out =>
      have len : p.length-1+1 = p.length := by omega
      have dropEq : out.drop (p.length-1) = incoming := by
        rw [← List.drop_succ_cons (a:=a), len]
        exact h
      cases incoming with
      | nil =>
        have e := congrArg List.length dropEq
        simp at e
        simp only [List.length_cons] at enough
        have ef : fuel = 0 := by omega
        subst fuel
        simp only [scan,List.append_nil,hit,Nat.lt_one_iff]
        constructor
        · intro ⟨eq,ok⟩
          exact ⟨0,by omega,by simpa using eq,by simpa using ok⟩
        · rintro ⟨off,hlt,eq,ok⟩
          have e : off = 0 := by omega
          subst off
          exact ⟨by simpa using eq,by simpa using ok⟩
      | cons b inc =>
        have roll := slide_correct radix digit (p.length-1) (a:=a) dropEq
        rw [len] at roll
        have hi : out.drop p.length = inc := by
          rw [← len,List.drop_add_one_eq_tail_drop,dropEq]
          rfl
        simp only [scan,List.mem_append,hit,roll]
        rw [ih (s+1) out inc hi (by simp only [List.length_cons] at enough; omega)]
        constructor
        · rintro (⟨eq,ok⟩ | ⟨o,ho,eq,ok⟩)
          · exact ⟨0,by omega,by simpa using eq,by simpa using ok⟩
          · exact ⟨o+1,by omega,by omega,by simpa using ok⟩
        · rintro ⟨o,ho,eq,ok⟩
          cases o with
          | zero => exact Or.inl ⟨by simpa using eq,by simpa using ok⟩
          | succ o => exact Or.inr ⟨o,by omega,by omega,by simpa using ok⟩

theorem run_correct (p t : List α) (s : ℕ) :
    s ∈ run radix digit p t ↔ MatchAt p t s := by
  cases p with
  | nil => simp [run,matchAt_empty]; omega
  | cons c p =>
    by_cases h : (c::p).length ≤ t.length
    · simp only [run,List.isEmpty_cons,Bool.false_eq_true,if_false,if_pos h]
      rw [scan_spec radix digit (c::p) (by simp) (t.length-(c::p).length+1) 0 t _ rfl (by omega)]
      constructor
      · rintro ⟨i,lt,eq,matchEq⟩
        subst s
        exact ⟨by omega, by simpa only [Nat.zero_add] using matchEq⟩
      · intro w
        exact ⟨s,by have := w.fits; omega,by simp,w.2⟩
    · simp only [run,List.isEmpty_cons,Bool.false_eq_true,if_false,if_neg h,List.not_mem_nil,false_iff]
      intro w
      have := w.fits
      omega

/-- All alignments at which the exact verification branch is entered.
The rolling recurrence is justified by `slide_correct`. -/
def hashHits (p t : List α) : List ℕ :=
  (alignments p t).filter fun s => hash radix digit ((t.drop s).take p.length) = hash radix digit p

def verificationComparisons (p t : List α) : ℕ :=
  ((hashHits radix digit p t).map fun s => (prefixCheck p (t.drop s)).2).sum

theorem verification_budget (p t : List α) :
    verificationComparisons radix digit p t ≤ (hashHits radix digit p t).length*p.length := by
  have bound (ss : List ℕ) :
      (ss.map fun s => (prefixCheck p (t.drop s)).2).sum ≤ ss.length*p.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have q := prefixCheck_cost p (t.drop s)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact bound _

theorem verification_worst_case (p t : List α) :
    verificationComparisons radix digit p t ≤ (t.length+1-p.length)*p.length := by
  apply (verification_budget radix digit p t).trans
  apply Nat.mul_le_mul_right
  simpa [hashHits,alignments] using (List.length_filter_le
    (p:=fun s => decide (hash radix digit ((t.drop s).take p.length) = hash radix digit p))
    (alignments p t))

end Match
/-- Textbook Rabin–Karp over a residue ring. Primality is unnecessary for
exactness because every hit is independently checked. -/
def matchMod [DecidableEq α] (radix modulus : ℕ) (digit : α → ℕ) (p t : List α) : List ℕ :=
  run (radix : ZMod modulus) (fun c => (digit c : ZMod modulus)) p t

theorem matchMod_correct [DecidableEq α] (radix modulus : ℕ) (digit : α → ℕ)
    (p t : List α) (s : ℕ) :
    s ∈ matchMod radix modulus digit p t ↔ MatchAt p t s :=
  run_correct _ _ _ _ _

/-- Exercise 32.2-1. The first three hits are spurious. -/
example :
    let t := [3,1,4,1,5,9,2,6,5,3,5,8,9,7,9,3]
    hashHits (10 : ZMod 11) (fun (c : ℕ) => (c : ZMod 11)) [2,6] t = [3,4,5,6] ∧
      matchMod 10 11 id [2,6] t = [6] := by decide +kernel

end CLRS.StringMatching.RabinKarp
