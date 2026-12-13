import Greedy.HuffmanBounds
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

namespace CLRS.Greedy.Huffman

def bitstrings : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (bitstrings k).map (false :: ·) ++ (bitstrings k).map (true :: ·)

theorem bitstrings_length (k : ℕ) : (bitstrings k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bitstrings,ih,pow_succ,Nat.mul_two]

theorem fixed_word_length (k : ℕ) (w : List Bool) (h : w ∈ bitstrings k) : w.length = k := by
  induction k generalizing w with
  | zero => simpa [bitstrings] using congrArg List.length (by simpa [bitstrings] using h : w = [])
  | succ k ih =>
    rw [bitstrings,List.mem_append] at h
    rcases h with h | h <;> obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h <;> simp [ih _ hv]

theorem bitstrings_nodup (k : ℕ) : (bitstrings k).Nodup := by
  induction k with
  | zero => simp [bitstrings]
  | succ k ih =>
    rw [bitstrings,List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2),?_⟩
    intro w hl hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hr
    simp at e

def shorter : ℕ → List (List Bool)
  | 0 => []
  | k+1 => shorter k ++ bitstrings k

theorem shorter_length (k : ℕ) : (shorter k).length + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shorter,List.length_append,bitstrings_length,pow_succ,Nat.mul_two]
    omega

theorem shorter_bound (k : ℕ) (w : List Bool) (h : w ∈ shorter k) :
    w.length < k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [shorter,List.mem_append] at h
    exact h.elim (fun h => (ih h).trans (Nat.lt_succ_self _))
      (fun h => by rw [fixed_word_length k w h]; omega)

theorem shorter_nodup (k : ℕ) : (shorter k).Nodup := by
  induction k with
  | zero => simp [shorter]
  | succ k ih =>
    rw [shorter,List.nodup_append]
    refine ⟨ih,bitstrings_nodup k,?_⟩
    intro w hl hr
    exact (Nat.not_lt_of_ge (fixed_word_length k w hr).ge) (shorter_bound k w hl)

theorem shorter_bits (k : ℕ) :
    ((shorter k).map List.length).sum + 2*2^k = k*2^k+2 := by
  have const (xs : List (List Bool)) (n : ℕ) (h : ∀ a ∈ xs, a.length = n) :
      (xs.map List.length).sum = n * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      rw [h x (by simp), ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),Nat.add_comm]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shorter,List.map_append,List.sum_append,const (bitstrings k) k (fixed_word_length k),
      bitstrings_length,pow_succ,Nat.mul_two,Nat.add_mul,one_mul]
    rw [Nat.mul_add k]
    omega

/-- All 256 eight-bit files can be given distinct codewords whose total
length is 1546 if the message boundary is given out of band. This collection
uses every word shorter than eight bits and one eight-bit word. -/
def framedByteCodes := shorter 8 ++ [List.replicate 8 false]

theorem framedByteCodes_length : framedByteCodes.length = 256 := by
  simpa [framedByteCodes] using shorter_length 8

theorem framedByteCodes_nodup : framedByteCodes.Nodup := by
  refine List.nodup_append.mpr ⟨shorter_nodup 8,by simp,?_⟩
  intro w hl hr
  have eq : w = List.replicate 8 false := by simpa using hr
  subst w
  simpa using shorter_bound 8 _ hl

theorem framedByteCodes_bits : (framedByteCodes.map List.length).sum = 1546 := by
  have h := shorter_bits 8
  simp only [framedByteCodes,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.length_replicate,List.sum_nil,Nat.add_zero]
  norm_num at h
  omega

/-- An injective code with expected saving greater than one bit, under a
fixed known input width and externally available codeword boundaries. -/
def framedEncode (i : Fin 256) : List Bool :=
  framedByteCodes[↑i]'(framedByteCodes_length.symm ▸ i.isLt)

set_option maxRecDepth 8192 in
theorem framedEncode_injective : Function.Injective framedEncode := by
  intro i j h
  have e : (⟨↑i,framedByteCodes_length.symm ▸ i.isLt⟩ : Fin framedByteCodes.length) =
      ⟨↑j,framedByteCodes_length.symm ▸ j.isLt⟩ :=
    List.nodup_iff_injective_getElem.mp framedByteCodes_nodup h
  apply Fin.ext
  exact congrArg Fin.val e

theorem framed_saves_more_than_one :
    (framedByteCodes.map List.length).sum + framedByteCodes.length < 8 * framedByteCodes.length := by
  rw [framedByteCodes_bits,framedByteCodes_length]; decide

end CLRS.Greedy.Huffman
