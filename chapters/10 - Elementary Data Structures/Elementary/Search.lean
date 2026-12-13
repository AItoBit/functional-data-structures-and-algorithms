import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt

/-! Compact-list search in sorted-rank coordinates. A permutation maps the
compact storage addresses to ranks. The sentinel rank `n` is NIL. The
stopping rank is the first key at least the query, or NIL if none exists. -/
namespace CLRS.Elementary.CompactSearch

/-- An eligible sample jumps forward without crossing the stopping rank. -/
def jump (q i j : ℕ) : ℕ := if i < j ∧ j ≤ q then j else i

theorem jump_ge (q i j : ℕ) : i ≤ jump q i j := by
  unfold jump
  split_ifs <;> omega

theorem jump_le {q i j : ℕ} (h : i ≤ q) : jump q i j ≤ q := by
  unfold jump
  split_ifs <;> omega

theorem jump_mono (q j : ℕ) : Monotone fun i => jump q i j := by
  intro a b hab
  unfold jump
  change (if a < j ∧ j ≤ q then j else a) ≤ (if b < j ∧ j ≤ q then j else b)
  split_ifs <;> omega

/-- Best position after processing the random samples, including padding by
unused draws if the search has already found the query. -/
def sampled (q : ℕ) : List ℕ → ℕ → ℕ
  | [], i => i
  | j :: js, i => sampled q js (jump q i j)

theorem sampled_le {q i : ℕ} (draws : List ℕ) (h : i ≤ q) :
    sampled q draws i ≤ q := by
  induction draws generalizing i with
  | nil => exact h
  | cons j js ih => exact ih (jump_le h)

theorem sampled_ge (q i : ℕ) (draws : List ℕ) : i ≤ sampled q draws i := by
  induction draws generalizing i with
  | nil => exact le_rfl
  | cons j js ih => exact (jump_ge q i j).trans (ih _)

/-- Sequential forward search followed by the chapter's final equality test.
A result of `q` represents the stopping rank before the final test. -/
def sequential (q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (i, 0)
  | fuel + 1, i =>
    if i < q then
      let tail := sequential q fuel (i + 1)
      (tail.1, tail.2 + 1)
    else (i, 0)

theorem sequential_spec {q i fuel : ℕ} (hi : i ≤ q) (h : q - i ≤ fuel) :
    sequential q fuel i = (q, q - i) := by
  induction fuel generalizing i with
  | zero =>
    have : i = q := by omega
    subst i
    simp [sequential]
  | succ f ih =>
    by_cases hlt : i < q
    · have he := ih (i := i + 1) (by omega) (by omega)
      simp [sequential, hlt, he]
      omega
    · have : i = q := by omega
      subst i
      simp [sequential]

/-- Search with a tape of random samples. When supplied at least `q-i`
samples from position `i`, this tape contains every draw needed by the
interleaved algorithm. The empty-tape case performs sequential search. -/
def interleaved (q : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], i => sequential q (q - i) i
  | j :: js, i =>
    if i < q then
      let p := jump q i j
      if p = q then (q, 1)
      else
        let tail := interleaved q js (p + 1)
        (tail.1, tail.2 + 1)
    else (i, 0)

/-- Cost of the two-loop variant. An iteration that finds the target stops
both loops. The sequential phase uses the remaining distance as fuel. -/
def splitSearch (q : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], i => sequential q (q - i) i
  | j :: js, i =>
    let p := jump q i j
    if i < q ∧ p = q then (q, 1)
    else
      let tail := splitSearch q js p
      (tail.1, tail.2 + 1)

theorem interleaved_spec {q i : ℕ} (draws : List ℕ) (h : i ≤ q) :
    (interleaved q draws i).1 = q ∧ (interleaved q draws i).2 ≤ q - i := by
  induction draws generalizing i with
  | nil => simp [interleaved, sequential_spec h]
  | cons j js ih =>
    by_cases hi : i < q
    · have lower := jump_ge q i j
      have upper := jump_le (j := j) h
      by_cases hp : jump q i j = q
      · simp [interleaved, hi, hp]
        omega
      · have result := ih (i := jump q i j + 1) (by omega)
        simp [interleaved, hi, hp, result.1]
        omega
    · have : i = q := by omega
      subst i
      simp [interleaved]

theorem split_spec {q i : ℕ} (draws : List ℕ) (h : i ≤ q) :
    (splitSearch q draws i).1 = q ∧
      (splitSearch q draws i).2 ≤ draws.length + (q - sampled q draws i) := by
  induction draws generalizing i with
  | nil => simp [splitSearch, sequential_spec h, sampled]
  | cons j js ih =>
    by_cases hp : i < q ∧ jump q i j = q
    · simp [splitSearch, hp]
      omega
    · have result := ih (jump_le (j := j) h)
      simp [splitSearch, sampled, hp, result.1]
      omega

/-- A pointwise comparison on the same initial random draws. The interleaved
search may take additional draws, which never increase its remaining work
above the sequential distance used by the two-loop search. -/
theorem interleaved_le_split {q a b : ℕ} (pre post : List ℕ)
    (hab : b ≤ a) (ha : a ≤ q) :
    (interleaved q (pre ++ post) a).2 ≤ (splitSearch q pre b).2 := by
  induction pre generalizing a b with
  | nil =>
    have hs := sequential_spec (show b ≤ q by omega) (show q - b ≤ q - b by rfl)
    simp only [List.nil_append, splitSearch, hs]
    have hr := (interleaved_spec post ha).2
    omega
  | cons j js ih =>
    have hj : jump q b j ≤ jump q a j := jump_mono q j hab
    have hu := jump_le (j := j) ha
    have hb : b ≤ q := hab.trans ha
    by_cases hlt : a < q
    · have hblt : b < q := by omega
      by_cases hpa : jump q a j = q
      · simp only [List.cons_append, interleaved, if_pos hlt, if_pos hpa]
        simp only [splitSearch]
        split <;> simp
      · have hpb : ¬ (b < q ∧ jump q b j = q) := by omega
        have result := ih (a := jump q a j + 1) (b := jump q b j) (by omega) (by omega)
        simpa [interleaved, hlt, hpa, splitSearch, hpb] using Nat.succ_le_succ result
    · simp [interleaved, hlt]

theorem same_answer {q i : ℕ} (pre post : List ℕ) (h : i ≤ q) :
    (interleaved q (pre ++ post) i).1 = (splitSearch q pre i).1 := by
  rw [(interleaved_spec _ h).1, (split_spec _ h).1]

/-- Repeated equal keys cannot provide eligible jumps, even on a compact list. -/
def keyedJump {α : Type*} [LinearOrder α] (keys : ℕ → α) (target : α) (i j : ℕ) : ℕ :=
  if keys i < keys j ∧ keys j ≤ target then j else i

theorem constant_keys_no_jump {α : Type*} [LinearOrder α] (key target : α) (i j : ℕ) :
    keyedJump (fun _ => key) target i j = i := by simp [keyedJump]

theorem keyed_jump_rank {α : Type*} [LinearOrder α] (keys : ℕ → α)
    (h : StrictMono keys) (q i j : ℕ) :
    keyedJump keys (keys q) i j = jump q i j := by
  simp [keyedJump, jump, h.lt_iff_lt, h.le_iff_le]

end CLRS.Elementary.CompactSearch
