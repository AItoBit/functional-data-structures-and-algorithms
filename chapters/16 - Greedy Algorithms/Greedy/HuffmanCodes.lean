import Greedy.Huffman
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace CLRS.Greedy.Huffman

/-- Prefix-code trees may have an occupied branch with no sibling. -/
inductive PrefixTree where
  | leaf (w : ℕ)
  | branch (side : Bool) (child : PrefixTree)
  | fork (left right : PrefixTree)

def prefixWeight : PrefixTree → ℕ
  | .leaf w => w
  | .branch _ t => prefixWeight t
  | .fork l r => prefixWeight l + prefixWeight r

def prefixCost : PrefixTree → ℕ
  | .leaf _ => 0
  | .branch _ t => prefixCost t + prefixWeight t
  | .fork l r => prefixCost l + prefixCost r + prefixWeight l + prefixWeight r

def HasUnary : PrefixTree → Prop
  | .leaf _ => False
  | .branch _ _ => True
  | .fork l r => HasUnary l ∨ HasUnary r

def Positive : PrefixTree → Prop
  | .leaf w => 0 < w
  | .branch _ t => Positive t
  | .fork l r => Positive l ∧ Positive r

def compress : PrefixTree → Tree
  | .leaf w => .leaf w
  | .branch _ t => compress t
  | .fork l r => .fork (compress l) (compress r)

def prefixLeaves : PrefixTree → List ℕ
  | .leaf w => [w]
  | .branch _ t => prefixLeaves t
  | .fork l r => prefixLeaves l ++ prefixLeaves r

@[simp] theorem compress_leaves (t : PrefixTree) : leaves (compress t) = prefixLeaves t := by
  induction t <;> simp [compress,leaves,prefixLeaves, *]

@[simp] theorem compress_weight (t : PrefixTree) : weight (compress t) = prefixWeight t := by
  induction t <;> simp [compress,weight,prefixWeight, *]

theorem positive_weight (t : PrefixTree) (h : Positive t) : 0 < prefixWeight t := by
  induction t with
  | leaf w => exact h
  | branch c t ih => exact ih h
  | fork l r il ir => exact Nat.add_pos_left (il h.1) _

/-- Exercise 16.3-2. At positive frequencies a unary edge can be removed
without changing any symbol frequency, and the total cost strictly falls. -/
theorem prune_cost (t : PrefixTree) (hp : Positive t) :
    cost (compress t) ≤ prefixCost t ∧ (HasUnary t → cost (compress t) < prefixCost t) := by
  induction t with
  | leaf w => simp [compress,cost,prefixCost,HasUnary]
  | branch d t ih =>
    have w := positive_weight t hp
    have le := (ih hp).1
    change cost (compress t) ≤ prefixCost t + prefixWeight t ∧ (True → _)
    change cost (compress t) ≤ prefixCost t + prefixWeight t ∧
      (True → cost (compress t) < prefixCost t + prefixWeight t)
    omega
  | fork l r il ir =>
    obtain ⟨hl,sl⟩ := il hp.1
    obtain ⟨hr,sr⟩ := ir hp.2
    simp only [compress,cost,prefixCost,compress_weight,HasUnary]
    refine ⟨by omega,?_⟩
    rintro (q | q)
    · have h := sl q; omega
    · have h := sr q; omega

def words : Tree → List (List Bool × ℕ)
  | .leaf w => [([],w)]
  | .fork l r =>
    (words l).map (fun p => (false :: p.1,p.2)) ++
    (words r).map (fun p => (true :: p.1,p.2))

def PrefixFree (xs : List (List Bool × ℕ)) :=
  xs.Pairwise (fun a b => ¬ a.1 <+: b.1 ∧ ¬ b.1 <+: a.1)

theorem words_prefix (t : Tree) : PrefixFree (words t) := by
  induction t with
  | leaf w => simp [words,PrefixFree]
  | fork l r il ir =>
    unfold PrefixFree at *
    rw [words,List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (il.imp ?_),List.pairwise_map.mpr (ir.imp ?_),?_⟩
    · intro a b h
      simpa using h
    · intro a b h
      simpa using h
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      simp

theorem words_symbols (t : Tree) : (words t).map Prod.snd = leaves t := by
  induction t with
  | leaf w => rfl
  | fork l r il ir => simp [words,leaves,List.map_map,Function.comp_def,il,ir]

theorem cost_words (t : Tree) : ((words t).map (fun p => p.1.length*p.2)).sum = cost t := by
  have shift (xs : List (List Bool × ℕ)) :
      (xs.map (fun p => (p.1.length+1)*p.2)).sum =
        (xs.map (fun p => p.1.length*p.2)).sum + (xs.map Prod.snd).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul] at *
      omega
  induction t with
  | leaf w => simp [words,cost]
  | fork l r il ir =>
    simp only [words,List.map_append,List.map_map,Function.comp_def,List.length_cons,List.sum_append]
    rw [shift,shift,il,ir,words_symbols,words_symbols,← weight_sum,← weight_sum]
    simp only [cost]
    omega

/-- The node mask is the preorder sequence, one bit for each leaf or fork. -/
def mask : Tree → List Bool
  | .leaf _ => [false]
  | .fork l r => true :: mask l ++ mask r

theorem mask_length (t : Tree) : (mask t).length + 1 = 2 * (leaves t).length := by
  induction t with
  | leaf w => rfl
  | fork l r il ir => simp only [mask,leaves,List.length_cons,List.length_append]; omega

/-- Consume the node mask and leaf labels, returning the unused tails. -/
def parse : ℕ → List Bool → List ℕ → Option (Tree × List Bool × List ℕ)
  | 0, _, _ => none
  | _+1, [], _ => none
  | _+1, false :: bits, a :: as => some (.leaf a,bits,as)
  | _+1, false :: _, [] => none
  | n+1, true :: bits, labels => do
    let (l,b,s) ← parse n bits labels
    let (r,b,s) ← parse n b s
    pure (.fork l r,b,s)

theorem parse_roundtrip (t : Tree) (fuel : ℕ) (h : height t < fuel) (b : List Bool) (s : List ℕ) :
    parse fuel (mask t ++ b) (leaves t ++ s) = some (t,b,s) := by
  induction t generalizing fuel b s with
  | leaf w =>
    cases fuel with
    | zero => simp [height] at h
    | succ n => rfl
  | fork l r il ir =>
    cases fuel with
    | zero => simp [height] at h
    | succ n =>
      have hl : height l < n := by simp only [height] at h; omega
      have hr : height r < n := by simp only [height] at h; omega
      simp only [mask,leaves,List.cons_append,List.append_assoc,parse]
      rw [il _ hl]
      simp [ir _ hr]

def packedLabels (t : Tree) (n : ℕ) : List (BitVec (Nat.clog 2 n)) :=
  (leaves t).map (BitVec.ofNat (Nat.clog 2 n))

theorem packedLabels_roundtrip (t : Tree) (n : ℕ) (hn : ∀ a ∈ leaves t, a < n) :
    (packedLabels t n).map BitVec.toNat = leaves t := by
  have bound : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) _
  have helper (xs : List ℕ) (h : ∀ a ∈ xs, a < n) :
      (xs.map (BitVec.ofNat (Nat.clog 2 n))).map BitVec.toNat = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ha := h a (by simp)
      simp only [List.map_cons,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (ha.trans_le bound)]
      exact congrArg (a :: ·) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
  exact helper (leaves t) hn

theorem mask_height (t : Tree) : height t < (mask t).length := by
  induction t with
  | leaf w => simp [height,mask]
  | fork l r il ir =>
    simp only [height,mask,List.length_cons,List.length_append]
    omega

def encodedBits (t : Tree) (n : ℕ) := (mask t).length +
  (packedLabels t n).length * Nat.clog 2 n

theorem serialized_exact (t : Tree) (n : ℕ) (size : (leaves t).length = n) :
    encodedBits t n = 2*n-1 + n * Nat.clog 2 n := by
  have h := mask_length t
  simp only [encodedBits,packedLabels,List.length_map,size]
  omega

theorem packed_roundtrip (t : Tree) (n : ℕ) (labelsValid : ∀ a ∈ leaves t, a < n) :
    parse (mask t).length (mask t) ((packedLabels t n).map BitVec.toNat) = some (t,[],[]) := by
  have e := parse_roundtrip t _ (mask_height t) [] []
  simpa [packedLabels_roundtrip t n labelsValid] using e

end CLRS.Greedy.Huffman
