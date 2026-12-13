import Elementary.CompactSwap
import Mathlib.Data.List.Range
import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Fin
namespace CLRS.Elementary.Objects

variable {α : Type*}

def MeteredStore (α : Type*) := Columns α × Address × ℕ

/-- Move the current live record into the next unused compact position. The
fuel is the length of the live chain. One iteration keeps only the two roots
and a constant-size swap buffer. The count records swaps. -/
def sweep : ℕ → Columns α → ℕ → Address → Address → MeteredStore α
  | 0, m, _, _, free => (m, free, 0)
  | _+1, m, _, none, free => (m, free, 0)
  | n+1, m, start, some p, free =>
    let r := sweep n (swapRecords m p start) (start+1)
      ((m.next p).map (swap p start)) (free.map (swap p start))
    (r.1, r.2.1, r.2.2 + 1)

def Renames (m m' : Columns α) (f : ℕ → ℕ) : Prop :=
  ∀ i, m'.key (f i) = m.key i ∧
       m'.next (f i) = (m.next i).map f ∧ m'.prev (f i) = (m.prev i).map f

theorem Renames.refl (m : Columns α) : Renames m m id := by
  intro i
  simp

theorem Renames.trans {m m' m'' : Columns α} {f g : ℕ → ℕ}
    (h : Renames m m' f) (h' : Renames m' m'' g) :
    Renames m m'' (g ∘ f) := by
  intro i
  rcases h i with ⟨hk,hn,hp⟩
  rcases h' (f i) with ⟨hk',hn',hp'⟩
  refine ⟨hk'.trans hk, ?_, ?_⟩
  · simpa only [Function.comp_apply, hn, Option.map_map] using hn'
  · simpa only [Function.comp_apply, hp, Option.map_map] using hp'

theorem Renames.swapRecords {m : Columns α} (h : PairedLinks m) (a b : ℕ) :
    Renames m (swapRecords m a b) (swap a b) := by
  rw [swapRecords_equiv h]
  intro i
  simp

theorem Follows_map {next next' : ℕ → Address} {h : Address} {ps : List ℕ}
    {f : ℕ → ℕ} (link : ∀ i, next' (f i) = (next i).map f)
    (chain : FreeChain next h ps) :
    FreeChain next' (h.map f) (ps.map f) := by
  induction ps generalizing h with
  | nil => simp_all [FreeChain]
  | cons p ps ih =>
    simp only [FreeChain] at chain
    simp [FreeChain, chain.1, link, ih chain.2]

theorem swap_below {p i x : ℕ} (hp : i ≤ p) (hx : x < i) : swap p i x = x :=
  swap_other (by omega) (by omega)

theorem swap_inside {p i cap x : ℕ} (hp : p < cap) (hi : i < cap) :
    swap p i x < cap ↔ x < cap := by
  by_cases a : x = p <;> by_cases b : x = i <;> simp_all [swap]

theorem swap_after {p i x : ℕ} (h : i ≤ p) (hx : i ≤ x) (ne : x ≠ p) :
    i+1 ≤ swap p i x := by
  by_cases eq : x = i
  · have : i < p := by omega
    simpa [eq] using this
  · simpa [swap, eq, ne] using (show i + 1 ≤ x by omega)

theorem range'_succ (i n : ℕ) : List.range' i (n+1) = i :: List.range' (i+1) n := rfl

private theorem sweep_correct_length (k : ℕ) (m : Columns α) (i cap : ℕ)
    (h free : Address) (ps : List ℕ) (len : ps.length = k)
    (pair : PairedLinks m) (chain : FreeChain m.next h ps) (distinct : ps.Nodup)
    (bounds : ∀ x ∈ ps, i ≤ x ∧ x < cap) :
    let r := sweep ps.length m i h free
    ∃ f : ℕ → ℕ,
      Function.Injective f ∧ Renames m r.1 f ∧
      (∀ x < i, f x = x) ∧ (∀ x, f x < cap ↔ x < cap) ∧
      ps.map f = List.range' i ps.length ∧ r.2.1 = free.map f ∧
      r.2.2 = ps.length ∧ PairedLinks r.1 := by
  induction k generalizing m i h free ps with
  | zero =>
    have hp : ps = [] := List.length_eq_zero_iff.mp len
    subst ps
    exact ⟨id, fun _ _ e => e, Renames.refl m, fun _ _ => rfl,
      fun _ => Iff.rfl, rfl, by simp [sweep], rfl, pair⟩
  | succ k ih =>
    cases ps with
    | nil => simp at len
    | cons p ps =>
      have len' : ps.length = k := by simpa using len
      simp only [FreeChain] at chain
      rcases chain with ⟨rfl, follows⟩
      have pi := (bounds p (by simp)).1
      have pc := (bounds p (by simp)).2
      have ic : i < cap := by omega
      have rel := Renames.swapRecords pair p i
      have pair' : PairedLinks (swapRecords m p i) := by
        rw [swapRecords_equiv pair]
        exact rename_paired pair p i
      have bounds' : ∀ x ∈ ps.map (swap p i), i+1 ≤ x ∧ x < cap := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
        have hyb := bounds y (by simp [hy])
        have nyp : y ≠ p := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ hy)
        exact ⟨swap_after pi hyb.1 nyp, (swap_inside pc ic).mpr hyb.2⟩
      have distinct' : (ps.map (swap p i)).Nodup :=
        (List.nodup_cons.mp distinct).2.map (swap_injective p i)
      have follows' := Follows_map (fun j => (rel j).2.1) follows
      obtain ⟨f,inj,rs,below,inside,mapped,freed,count,paired⟩ :=
        ih (swapRecords m p i) (i+1)
          ((m.next p).map (swap p i)) (free.map (swap p i)) (ps.map (swap p i))
          (by simpa using len') pair' follows' distinct' bounds'
      simp only [List.length_map] at rs freed count paired
      let r := sweep ps.length (swapRecords m p i) (i+1)
        ((m.next p).map (swap p i)) (free.map (swap p i))
      change Renames (swapRecords m p i) r.1 f at rs
      change r.2.1 = (free.map (swap p i)).map f at freed
      change r.2.2 = ps.length at count
      change PairedLinks r.1 at paired
      simp only [List.length_cons, sweep]
      refine ⟨f ∘ swap p i, inj.comp (swap_injective p i), rel.trans rs, ?_, ?_, ?_, ?_, ?_, paired⟩
      · intro x hx
        simp only [Function.comp_apply, swap_below pi hx]
        exact below x (by omega)
      · intro x
        exact (inside (swap p i x)).trans (swap_inside pc ic)
      · simp only [List.map_cons, Function.comp_apply, swap_left, range'_succ, List.length_cons]
        rw [below i (by omega)]
        simp only [List.length_map] at mapped
        simpa only [List.map_map] using congrArg (List.cons i) mapped
      · simpa only [Option.map_map] using freed
      · change r.2.2 + 1 = ps.length + 1
        rw [count]

theorem sweep_correct (m : Columns α) (i cap : ℕ) (h free : Address) (ps : List ℕ)
    (pair : PairedLinks m) (chain : FreeChain m.next h ps) (distinct : ps.Nodup)
    (bounds : ∀ x ∈ ps, i ≤ x ∧ x < cap) :
    let r := sweep ps.length m i h free
    ∃ f : ℕ → ℕ,
      Function.Injective f ∧ Renames m r.1 f ∧
      (∀ x < i, f x = x) ∧ (∀ x, f x < cap ↔ x < cap) ∧
      ps.map f = List.range' i ps.length ∧ r.2.1 = free.map f ∧
      r.2.2 = ps.length ∧ PairedLinks r.1 :=
  sweep_correct_length ps.length m i cap h free ps rfl pair chain distinct bounds


/-- Tail-recursive traversal with constant control state. In an array machine
each iteration applies the fixed-size edit implemented by swapRecords. -/
def sweepLoop : ℕ → Columns α → ℕ → Address → Address → ℕ → MeteredStore α
  | 0, m, _, _, free, cost => (m, free, cost)
  | _+1, m, _, none, free, cost => (m, free, cost)
  | n+1, m, start, some p, free, cost =>
    sweepLoop n (swapRecords m p start) (start+1)
      ((m.next p).map (swap p start)) (free.map (swap p start)) (cost+1)

theorem sweepLoop_eq (n : ℕ) (m : Columns α) (start : ℕ) (h free : Address) (c : ℕ) :
    let r := sweep n m start h free
    sweepLoop n m start h free c = (r.1, r.2.1, r.2.2 + c) := by
  induction n generalizing m start h free c with
  | zero => simp [sweepLoop, sweep]
  | succ n ih =>
    cases h with
    | none => simp [sweepLoop, sweep]
    | some p =>
      simp only [sweepLoop, sweep]
      rw [ih]
      congr 2
      omega

structure Layout (α : Type*) where
  memory : Columns α
  head : Address
  free : Address

/-- Exercise 10.3-5. The caller supplies the length of the live chain. -/
def compactify (s : Layout α) (n : ℕ) : Layout α × ℕ :=
  let r := sweepLoop n s.memory 0 s.head s.free 0
  (⟨r.1, if n = 0 then none else some 0, r.2.1⟩, r.2.2)

theorem FreeChain.first_eq {next : ℕ → Address} {h : Address} {ps : List ℕ}
    (chain : FreeChain next h ps) : h = first ps := by
  cases ps with
  | nil => exact chain
  | cons p ps => exact chain.1

theorem traverse_eq_keys {m : Columns α} {ps : List ℕ} {h : Address}
    (chain : FreeChain m.next h ps) : traverse m ps.length h = ps.map m.key := by
  induction ps generalizing h with
  | nil => simp [traverse]
  | cons p ps ih =>
    rcases chain with ⟨rfl, follows⟩
    simp [traverse, ih follows]

theorem compactify_correct (s : Layout α) (cap : ℕ) (live holes : List ℕ)
    (pair : PairedLinks s.memory)
    (lchain : FreeChain s.memory.next s.head live)
    (fchain : FreeChain s.memory.next s.free holes)
    (partition : ∀ i, i ∈ live ++ holes ↔ i < cap)
    (unique : (live ++ holes).Nodup) :
    let r := compactify s live.length
    FreeChain r.1.memory.next r.1.head (List.range' 0 live.length) ∧
    (∃ slots, FreeChain r.1.memory.next r.1.free slots ∧ slots.Nodup ∧
      ∀ i, i ∈ slots ↔ live.length ≤ i ∧ i < cap) ∧
    traverse r.1.memory live.length r.1.head = traverse s.memory live.length s.head ∧
    PairedLinks r.1.memory ∧ r.2 = live.length := by
  have lu := (List.nodup_append.mp unique).1
  have fu := (List.nodup_append.mp unique).2.1
  have dis := (List.nodup_append.mp unique).2.2
  obtain ⟨f,inj,rs,_,inside,mapped,freed,count,paired⟩ :=
    sweep_correct s.memory 0 cap s.head s.free live pair lchain lu
      (fun x hx => ⟨Nat.zero_le _, (partition x).mp (List.mem_append_left _ hx)⟩)
  let r := sweep live.length s.memory 0 s.head s.free
  change Renames s.memory r.1 f at rs
  change r.2.1 = s.free.map f at freed
  change r.2.2 = live.length at count
  change PairedLinks r.1 at paired
  have lives := Follows_map (fun x => (rs x).2.1) lchain
  have holes' := Follows_map (fun x => (rs x).2.1) fchain
  rw [mapped] at lives
  have headEq : s.head.map f = if live.length = 0 then none else some 0 := by
    rw [lives.first_eq]
    cases live <;> rfl
  rw [headEq] at lives
  rw [← freed] at holes'
  have part (x : ℕ) : x ∈ live.map f ++ holes.map f ↔ x < cap := by
    have mappedBound : ∀ y, y < cap → f y < cap := fun y hy => (inside y).mpr hy
    have finInj : Function.Injective (fun y : Fin cap => (⟨f y, mappedBound y y.isLt⟩ : Fin cap)) :=
      fun x y h => Fin.ext (inj (congrArg Fin.val h))
    let g : Fin cap → Fin cap := fun y => ⟨f y, mappedBound y y.isLt⟩
    have onto : Function.Surjective g := Finite.surjective_of_injective finInj
    rw [← List.map_append]
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
      exact mappedBound y ((partition y).mp hy)
    · intro hc
      obtain ⟨y,hy⟩ := onto ⟨x,hc⟩
      have ex : f y = x := congrArg Fin.val hy
      exact List.mem_map.mpr ⟨y, (partition y).mpr y.isLt, ex⟩
  have holesMem (x : ℕ) : x ∈ holes.map f ↔ live.length ≤ x ∧ x < cap := by
    constructor
    · intro hx
      refine ⟨?_, (part x).mp (List.mem_append_right _ hx)⟩
      by_cases good : live.length ≤ x
      · exact good
      exfalso
      have hxl : x ∈ live.map f := by
        rw [mapped, List.mem_range'_1]
        omega
      obtain ⟨i,hi,ei⟩ := List.mem_map.mp hxl
      obtain ⟨j,hj,ej⟩ := List.mem_map.mp hx
      have eq := inj (ei.trans ej.symm)
      exact dis hi (eq.symm ▸ hj)
    · rintro ⟨hl,hc⟩
      rcases List.mem_append.mp ((part x).mpr hc) with contra | good
      · rw [mapped, List.mem_range'_1] at contra
        omega
      · exact good
  simp only [compactify, sweepLoop_eq, Nat.add_zero]
  change FreeChain r.1.next _ _ ∧ _ ∧ traverse r.1 _ _ = _ ∧ PairedLinks r.1 ∧ _
  refine ⟨lives, ⟨holes.map f, holes', fu.map inj, holesMem⟩, ?_, paired, count⟩
  have lens : (List.range' 0 live.length).length = live.length := List.length_range'
  have keys := traverse_eq_keys lives
  rw [lens] at keys
  rw [keys, traverse_eq_keys lchain, ← mapped, List.map_map]
  exact List.map_congr_left (fun x _ => (rs x).1)

/-- Live slots 2 → 0 and free slots 3 → 1 in an array of four records. -/
def interleaved : Layout ℕ :=
  ⟨⟨fun i => [4,0,13,0][i]?.getD 0,
    fun i => if i = 2 then some 0 else if i = 3 then some 1 else none,
    fun i => if i = 0 then some 2 else if i = 1 then some 3 else none⟩,
    some 2, some 3⟩

theorem compactify_example :
    let r := compactify interleaved 2
    traverse r.1.memory 2 r.1.head = [13,4] ∧
    r.1.free = some 3 ∧ r.1.memory.next 3 = some 2 ∧ r.2 = 2 := by decide

end CLRS.Elementary.Objects
