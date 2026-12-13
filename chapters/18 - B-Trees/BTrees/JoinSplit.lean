import BTrees.Join

namespace CLRS.BTrees.Join

abbrev Packed (α : Type) := (h : Nat) × Tree α h
abbrev Cut (α : Type) := Option (Packed α × Packed α)

def packedKeys (p : Packed α) : List α := keys p.2

@[simp] theorem packedJoin_keys (a : Packed α) (x : α) (b : Packed α) :
    packedKeys (join a.2 x b.2) = packedKeys a ++ [x] ++ packedKeys b :=
  join_keys _ _ _

def chooseCut [LinearOrder α] (x : α)
    (a : Packed α) (y : α) (b : Packed α)
    (cutLeft cutRight : Unit → Cut α) : Cut α :=
  if x < y then
    (cutLeft ()).map (fun (l,r) => (l, join r.2 y b.2))
  else if y < x then
    (cutRight ()).map (fun (l,r) => (join a.2 y l.2, r))
  else
    some (a,b)

/-- Each call to `chooseCut` selects at most one continuation. The explicit
thunks ensure that the algorithm visits only the chosen child. -/
def split [LinearOrder α] (x : α) : Tree α h → Cut α
  | .empty => none
  | .two a y b =>
    chooseCut x ⟨_,a⟩ y ⟨_,b⟩ (fun _ => split x a) (fun _ => split x b)
  | .three a y b z c =>
    chooseCut x ⟨_,a⟩ y ⟨_,Tree.two b z c⟩ (fun _ => split x a)
      (fun _ => chooseCut x ⟨_,b⟩ z ⟨_,c⟩ (fun _ => split x b) (fun _ => split x c))
  | .four a y b z c w d =>
    chooseCut x ⟨_,a⟩ y ⟨_,Tree.three b z c w d⟩ (fun _ => split x a)
      (fun _ =>
        chooseCut x ⟨_,b⟩ z ⟨_,Tree.two c w d⟩ (fun _ => split x b)
          (fun _ =>
            chooseCut x ⟨_,c⟩ w ⟨_,d⟩ (fun _ => split x c) (fun _ => split x d)))

def CutSpec (x : α) (source : List α) : Cut α → Prop
  | none => x ∉ source
  | some (l,r) => source = packedKeys l ++ [x] ++ packedKeys r

theorem chooseCut_spec [LinearOrder α] (x : α) (a : Packed α)
    (y : α) (b : Packed α) (fa fb : Unit → Cut α)
    (ord : (packedKeys a ++ [y] ++ packedKeys b).Pairwise (· < ·))
    (ha : CutSpec x (packedKeys a) (fa ()))
    (hb : CutSpec x (packedKeys b) (fb ())) :
    CutSpec x (packedKeys a ++ [y] ++ packedKeys b) (chooseCut x a y b fa fb) := by
  obtain ⟨oa, ob, both⟩ := List.pairwise_append.mp ord
  have ay : ∀ k ∈ packedKeys a, k < y := by
    intro k hk
    exact (List.pairwise_append.mp oa).2.2 k hk y (by simp)
  have by' : ∀ k ∈ packedKeys b, y < k := by
    intro k hk
    exact both y (by simp) k hk
  by_cases lt : x < y
  · rw [chooseCut, if_pos lt]
    cases ea : fa () with
    | none =>
      rw [ea] at ha
      change x ∉ packedKeys a at ha
      have nb : x ∉ packedKeys b := fun h => (by' x h).asymm lt
      simp [CutSpec, ha, nb, lt.ne]
    | some lr =>
      rcases lr with ⟨l,r⟩
      rw [ea] at ha
      change packedKeys a = packedKeys l ++ [x] ++ packedKeys r at ha
      change packedKeys a ++ [y] ++ packedKeys b = packedKeys l ++ [x] ++ packedKeys (join r.2 y b.2)
      simpa only [packedJoin_keys, List.append_assoc] using
        congrArg (fun ks => ks ++ [y] ++ packedKeys b) ha
  · rw [chooseCut, if_neg lt]
    by_cases gt : y < x
    · rw [if_pos gt]
      cases eb : fb () with
      | none =>
        rw [eb] at hb
        change x ∉ packedKeys b at hb
        have na : x ∉ packedKeys a := fun h => (ay x h).asymm gt
        simp [CutSpec, na, hb, gt.ne']
      | some lr =>
        rcases lr with ⟨l,r⟩
        rw [eb] at hb
        change packedKeys b = packedKeys l ++ [x] ++ packedKeys r at hb
        change packedKeys a ++ [y] ++ packedKeys b = packedKeys (join a.2 y l.2) ++ [x] ++ packedKeys r
        simpa only [packedJoin_keys, List.append_assoc] using
          congrArg (fun ks => packedKeys a ++ [y] ++ ks) hb
    · have eq := le_antisymm (le_of_not_gt gt) (le_of_not_gt lt)
      subst y
      simp [CutSpec]

theorem split_spec [LinearOrder α] (x : α) (t : Tree α h)
    (ord : (keys t).Pairwise (· < ·)) : CutSpec x (keys t) (split x t) := by
  have packed {j : Nat} (t : Tree α j) : packedKeys (⟨j,t⟩ : Packed α) = keys t := rfl
  have tailOrd (pre tail : List α) (h : (pre ++ tail).Pairwise (· < ·)) :
      tail.Pairwise (· < ·) := (List.pairwise_append.mp h).2.1
  have headOrd (pre tail : List α) (h : (pre ++ tail).Pairwise (· < ·)) :
      pre.Pairwise (· < ·) := (List.pairwise_append.mp h).1
  induction t with
  | empty => simp [split, CutSpec, keys]
  | two a y b ia ib =>
    exact chooseCut_spec x ⟨_,a⟩ y ⟨_,b⟩ (fun _ => split x a) (fun _ => split x b) ord
      (ia (headOrd _ [y] (headOrd _ _ ord))) (ib (tailOrd _ _ ord))
  | three a y b z c ia ib ic =>
    have ord' : ((keys a ++ [y]) ++ (keys b ++ [z] ++ keys c)).Pairwise (· < ·) := by
      simpa only [keys, List.append_assoc] using ord
    have ordbc := tailOrd _ _ ord'
    have hbc := chooseCut_spec x ⟨_,b⟩ z ⟨_,c⟩ (fun _ => split x b) (fun _ => split x c)
      ordbc (ib (headOrd _ [z] (headOrd _ _ ordbc))) (ic (tailOrd _ _ ordbc))
    have top := chooseCut_spec x ⟨_,a⟩ y ⟨_,Tree.two b z c⟩ (fun _ => split x a)
      (fun _ => chooseCut x ⟨_,b⟩ z ⟨_,c⟩ (fun _ => split x b) (fun _ => split x c)) ord'
      (ia (headOrd _ [y] (headOrd _ _ ord'))) hbc
    simpa only [split, packed, keys, List.append_assoc] using top
  | four a y b z c w d ia ib ic id =>
    have ord' : ((keys a ++ [y]) ++ (keys b ++ [z] ++ keys c ++ [w] ++ keys d)).Pairwise
        (· < ·) := by simpa only [keys, List.append_assoc] using ord
    have ordbcd : ((keys b ++ [z]) ++ (keys c ++ [w] ++ keys d)).Pairwise (· < ·) := by
      simpa only [List.append_assoc] using tailOrd _ _ ord'
    have ordcd := tailOrd _ _ ordbcd
    have hcd := chooseCut_spec x ⟨_,c⟩ w ⟨_,d⟩ (fun _ => split x c) (fun _ => split x d)
      ordcd (ic (headOrd _ [w] (headOrd _ _ ordcd))) (id (tailOrd _ _ ordcd))
    have hbcd := chooseCut_spec x ⟨_,b⟩ z ⟨_,Tree.two c w d⟩ (fun _ => split x b)
      (fun _ => chooseCut x ⟨_,c⟩ w ⟨_,d⟩ (fun _ => split x c) (fun _ => split x d)) ordbcd
      (ib (headOrd _ [z] (headOrd _ _ ordbcd))) hcd
    have top := chooseCut_spec x ⟨_,a⟩ y ⟨_,Tree.three b z c w d⟩ (fun _ => split x a)
      (fun _ => chooseCut x ⟨_,b⟩ z ⟨_,Tree.two c w d⟩ (fun _ => split x b)
        (fun _ => chooseCut x ⟨_,c⟩ w ⟨_,d⟩ (fun _ => split x c) (fun _ => split x d))) ord'
      (ia (headOrd _ [y] (headOrd _ _ ord'))) (by simpa only [packed, keys, List.append_assoc] using hbcd)
    simpa only [split, packed, keys, List.append_assoc] using top

theorem split_partition [LinearOrder α] (x : α) (t : Tree α h)
    (ord : (keys t).Pairwise (· < ·)) (l r : Packed α) (e : split x t = some (l,r)) :
    (packedKeys l).Pairwise (· < ·) ∧ (packedKeys r).Pairwise (· < ·) ∧
    packedKeys l = (keys t).filter (fun k => decide (k < x)) ∧
    packedKeys r = (keys t).filter (fun k => decide (x < k)) := by
  have eq := split_spec x t ord
  rw [e] at eq
  change keys t = packedKeys l ++ [x] ++ packedKeys r at eq
  rw [eq] at ord ⊢
  obtain ⟨olx, or, both⟩ := List.pairwise_append.mp ord
  obtain ⟨ol, _, low⟩ := List.pairwise_append.mp olx
  have below : ∀ a ∈ packedKeys l, a < x := fun a ha => low a ha x (by simp)
  have above : ∀ b ∈ packedKeys r, x < b := fun b hb => both x (by simp) b hb
  have lr : (packedKeys r).filter (fun b => decide (b < x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun b hb h => (not_lt_of_gt (above b hb)) (of_decide_eq_true h))
  have rl : (packedKeys l).filter (fun a => decide (x < a)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha h => (not_lt_of_gt (below a ha)) (of_decide_eq_true h))
  refine ⟨ol,or,?_,?_⟩
  · simp [List.filter_append, lr,
      List.filter_eq_self.mpr (fun a ha => decide_eq_true (below a ha))]
  · simp [List.filter_append, rl,
      List.filter_eq_self.mpr (fun b hb => decide_eq_true (above b hb))]

end CLRS.BTrees.Join
