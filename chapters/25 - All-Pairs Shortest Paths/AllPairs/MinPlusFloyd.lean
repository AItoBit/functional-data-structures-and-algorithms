import AllPairs.MinPlusOptimal
import AllPairs.Floyd

namespace CLRS.AllPairs.MinPlus

def encode (a : Matrix n) : Floyd.Weights (Fin n) :=
  fun i j => WithTop.recTopCoe (none : Option ℤ) some (a i j)

theorem encoded_edge (a : Matrix n) (i j : Fin n) (w : ℤ) :
    encode a i j = some w ↔ a i j = (w : Dist) := by
  let d := a i j
  change WithTop.recTopCoe (none : Option ℤ) some d = some w ↔ d = (w : Dist)
  induction d using WithTop.recTopCoe with
  | top => simp
  | coe x => simp

theorem encoded_walk (a : Matrix n) (i j : Fin n) (w : ℤ) :
    Floyd.Walk (encode a) i j w ↔ ∃ k, Walk a k i j w := by
  constructor
  · intro p
    induction p with
    | empty => exact ⟨0,.nil _⟩
    | edge h => exact ⟨1,by simpa using Walk.snoc (.nil _) ((encoded_edge _ _ _ _).mp h)⟩
    | comp _ _ il ir =>
      obtain ⟨p,hp⟩ := il
      obtain ⟨q,hq⟩ := ir
      exact ⟨p+q,hp.append hq⟩
  · rintro ⟨k,path⟩
    induction path with
    | nil => exact .empty _
    | snoc _ edge ih => exact .comp ih (.edge ((encoded_edge _ _ _ _).mpr edge))

def decode : Option ℤ → Dist
  | none => ⊤
  | some d => ↑d

theorem decode_atMost (d : Option ℤ) (w : ℤ) :
    decode d ≤ (w : Dist) ↔ Floyd.AtMost d w := by
  cases d <;> simp [decode,Floyd.AtMost]

/-- Min-plus repeated squaring and Floyd–Warshall compute the same
distances under the common finite shortest-walk hypotheses. -/
theorem fast_floyd_agree (a : Indexed n) (diag : ∀ i, read a i i = 0)
    (none : NoNegativeClosed (read a)) (i j : Fin n) :
    read (fast a) i j = decode (Floyd.view (Floyd.run (encode (read a))) i j) := by
  have nonneg : Floyd.NoNegativeClosed (encode (read a)) := by
    intro i w p
    obtain ⟨k,q⟩ := (encoded_walk _ _ _ _).mp p
    exact none i w k q
  apply dist_ext
  intro w
  rw [unrestricted (fast_bounded a) (Nat.le_pow_clog (by decide) _) diag none,
    decode_atMost,Floyd.run_correct _ nonneg]
  constructor
  · rintro ⟨x,le,k,p⟩
    exact ⟨x,(encoded_walk _ _ _ _).mpr ⟨k,p⟩,le⟩
  · rintro ⟨x,p,le⟩
    exact ⟨x,le,(encoded_walk _ _ _ _).mp p⟩

end CLRS.AllPairs.MinPlus
