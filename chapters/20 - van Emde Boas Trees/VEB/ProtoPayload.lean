import VEB.ProtoCounted

namespace CLRS.VEB.Proto

/-- Occupancy is indexed by a counted proto-vEB tree. Each key has a
bucket containing one payload for every copy of that key. -/
structure PayloadTree (h : ℕ) (α : Type) where
  index : CountTree h
  bucket : Fin (width h) → List α

def PayloadTree.valid (p : PayloadTree h α) : Prop :=
  Counts p.index ∧ Valid (forget p.index) ∧
    ∀ x, member (forget p.index) x = true ↔ p.bucket x ≠ []

def PayloadTree.empty (h : ℕ) : PayloadTree h α :=
  ⟨countEmpty h, fun _ => []⟩

theorem forget_empty (h : ℕ) : forget (countEmpty h) = empty h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change (forget (countEmpty h), fun _ : Fin (width h) => forget (countEmpty h)) =
      (empty h, fun _ : Fin (width h) => empty h)
    rw [ih]

theorem PayloadTree.empty_valid (h : ℕ) : (PayloadTree.empty h : PayloadTree h α).valid := by
  simp [PayloadTree.valid,PayloadTree.empty,forget_empty,countEmpty_counts,Proto.empty_valid]

def PayloadTree.replace (p : PayloadTree h α) (x : Fin (width h)) (items : List α) :
    PayloadTree h α :=
  ⟨(setCounted p.index x (!items.isEmpty)).1,
    fun y => if y = x then items else p.bucket y⟩

theorem PayloadTree.replace_valid (p : PayloadTree h α) (x : Fin (width h))
    (items : List α) (v : p.valid) : (p.replace x items).valid := by
  obtain ⟨c,s,b⟩ := v
  refine ⟨(setCounted_counts _ _ _ c).1,setCounted_valid _ _ _ c s,?_⟩
  intro y
  by_cases e : y = x
  · simp [PayloadTree.replace,setCounted_member,e,List.isEmpty_iff]
  · simpa [PayloadTree.replace,setCounted_member,e,List.isEmpty_iff] using b y

def PayloadTree.put (p : PayloadTree h α) (x : Fin (width h)) (value : α) : PayloadTree h α :=
  p.replace x (value :: p.bucket x)

def PayloadTree.take (p : PayloadTree h α) (x : Fin (width h)) :
    Option α × PayloadTree h α :=
  ((p.bucket x).head?,p.replace x (p.bucket x).tail)

theorem PayloadTree.put_valid (p : PayloadTree h α) (x : Fin (width h))
    (value : α) (v : p.valid) : (p.put x value).valid :=
  p.replace_valid x _ v

theorem PayloadTree.take_valid (p : PayloadTree h α) (x : Fin (width h))
    (v : p.valid) : (p.take x).2.valid :=
  p.replace_valid x _ v

@[simp] theorem PayloadTree.put_bucket (p : PayloadTree h α) (x : Fin (width h)) (v : α) :
    (p.put x v).bucket x = v :: p.bucket x := by simp [PayloadTree.put,PayloadTree.replace]

@[simp] theorem PayloadTree.take_bucket (p : PayloadTree h α) (x : Fin (width h)) :
    (p.take x).2.bucket x = (p.bucket x).tail := by simp [PayloadTree.take,PayloadTree.replace]

theorem PayloadTree.removed_payload (p : PayloadTree h α) (x : Fin (width h)) :
    (p.take x).1.toList ++ (p.take x).2.bucket x = p.bucket x := by
  simp only [PayloadTree.take_bucket,PayloadTree.take]
  cases p.bucket x <;> simp [PayloadTree.replace]

end CLRS.VEB.Proto
