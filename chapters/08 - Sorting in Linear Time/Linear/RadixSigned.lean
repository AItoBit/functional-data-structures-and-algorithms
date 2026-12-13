import Linear.RadixIntegers

namespace CLRS.Linear.Radix.Strings

variable {b : ℕ}

abbrev SignedWord (b : ℕ) := Bool × Word b

def signedValue (x : SignedWord b) : ℤ :=
  if x.1 then -(value x.2 : ℤ) else (value x.2 : ℤ)

/-- Separate the sign from the digit words in one pass. True means minus. -/
def splitSigns : List (SignedWord b) → List (Word b) × List (Word b)
  | [] => ([],[])
  | (true,w)::xs => let p := splitSigns xs; (w::p.1,p.2)
  | (false,w)::xs => let p := splitSigns xs; (p.1,w::p.2)

def signedSort (xs : List (SignedWord b)) : List (SignedWord b) :=
  let (negative,positive) := splitSigns xs
  ((numberSort negative).reverse.map fun w => (true,w)) ++
    ((numberSort positive).map fun w => (false,w))

theorem splitSigns_perm (xs : List (SignedWord b)) :
    (((splitSigns xs).1.map fun w => (true,w)) ++
      ((splitSigns xs).2.map fun w => (false,w))).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨neg,w⟩ := x
    cases neg
    · simpa only [splitSigns,List.map_cons] using List.perm_middle.trans (ih.cons (false,w))
    · exact ih.cons (true,w)

theorem signed_perm (xs : List (SignedWord b)) :
    (signedSort xs).Perm xs := by
  apply List.Perm.trans _ (splitSigns_perm xs)
  exact (((List.reverse_perm _).trans (number_perm _)).map _).append ((number_perm _).map _)

theorem signed_sorted (hb : 0 < b) (xs : List (SignedWord b))
    (canon : ∀ x ∈ xs, Canonical x.2) :
    (signedSort xs).Pairwise (fun a c => signedValue a ≤ signedValue c) := by
  have H (w : Word b) (hw : w ∈ (splitSigns xs).1) : Canonical w :=
    canon (true,w) ((splitSigns_perm xs).mem_iff.mp
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w,hw,rfl⟩))))
  have K (w : Word b) (hw : w ∈ (splitSigns xs).2) : Canonical w :=
    canon (false,w) ((splitSigns_perm xs).mem_iff.mp
      (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w,hw,rfl⟩))))
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr (List.pairwise_reverse.mpr ((number_sorted hb _ H).imp ?_)),
    List.pairwise_map.mpr ((number_sorted hb _ K).imp ?_),?_⟩
  · intro a c h
    simpa [signedValue] using Int.neg_le_neg_iff.mpr (Int.ofNat_le.mpr h)
  · intro a c h
    exact Int.ofNat_le.mpr h
  · intro a ha c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hc
    have H : (0:ℤ) ≤ value a := Int.ofNat_nonneg _
    have K : (0:ℤ) ≤ value c := Int.ofNat_nonneg _
    simp only [signedValue,if_true,if_false,Bool.false_eq_true]
    omega

def signedSize (xs : List (SignedWord b)) := potential (xs.map Prod.snd)

theorem signed_size (xs : List (SignedWord b)) :
    potential (splitSigns xs).1 + potential (splitSigns xs).2 = signedSize xs := by
  have h := potential_perm ((splitSigns_perm xs).map Prod.snd)
  simpa [signedSize,List.map_map,Function.comp_def,potential_append] using h

/-- Charge one pass for signs, and one pass for rebuilding the signed list. -/
def signedWork (xs : List (SignedWord b)) :=
  numberWork (splitSigns xs).1 + numberWork (splitSigns xs).2 + 2*xs.length

theorem signed_linear (xs : List (SignedWord b)) :
    signedWork xs ≤ (10+2*b)*signedSize xs+4 := by
  have h := Nat.add_le_add (number_linear (splitSigns xs).1) (number_linear (splitSigns xs).2)
  have L : xs.length ≤ signedSize xs := by
    simpa [signedSize] using length_le_potential (xs.map Prod.snd)
  unfold signedWork
  rw [Nat.add_mul]
  have e := signed_size xs
  rw [← e,Nat.mul_add]
  rw [Nat.add_mul,Nat.add_mul] at h
  rw [Nat.mul_add]
  omega

end CLRS.Linear.Radix.Strings
