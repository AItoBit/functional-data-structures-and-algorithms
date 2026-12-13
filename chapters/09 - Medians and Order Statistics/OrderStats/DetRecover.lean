import OrderStats.DetCertificate

/-! # Executable recovery from a comparison trace

Only position indices are inspected. The reachability routine saturates a
finite set by following observed comparison edges. -/
namespace CLRS.OrderStats.Det
open Finset Extrema

variable {n : ℕ}

def discover (es : List (Edge n)) (s : Finset (Fin n)) : Finset (Fin n) :=
  s ∪ (es.filter (fun pair => decide (pair.1 ∈ s))).toFinset.image Prod.snd

theorem mem_discover {es : List (Edge n)} {s : Finset (Fin n)} {v : Fin n} :
    v ∈ discover es s ↔ v ∈ s ∨ ∃ u ∈ s, (u,v) ∈ es := by
  constructor
  · intro h
    rcases mem_union.mp h with h|himage
    · exact Or.inl h
    · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp himage
      obtain ⟨he,hs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      exact Or.inr ⟨a,of_decide_eq_true hs,he⟩
  · rintro (h|⟨u,h,e⟩)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨_,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨e,decide_eq_true h⟩),rfl⟩)

def reached (es : List (Edge n)) (u : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u}
  | k+1 => discover es (reached es u k)

theorem reached_step (es : List (Edge n)) (u : Fin n) (k : ℕ) :
    reached es u k ⊆ reached es u (k+1) :=
  fun _ h => mem_discover.mpr (Or.inl h)

theorem reached_stays {es : List (Edge n)} {u : Fin n} {k : ℕ}
    (h : reached es u k = reached es u (k+1)) (l : ℕ) :
    reached es u k = reached es u (k+l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Nat.add_succ,reached,← ih,← reached,← h]

theorem reached_saturates (es : List (Edge n)) (u : Fin n) :
    reached es u n = reached es u (n+1) := by
  by_contra miss
  have E (k : ℕ) (h : k ≤ n) : reached es u k ≠ reached es u (k+1) := by
    intro e
    have a := reached_stays e (n-k)
    have b := reached_stays e (n-k+1)
    rw [show k+(n-k) = n by omega] at a
    rw [show k+(n-k+1) = n+1 by omega] at b
    exact miss (a.symm.trans b)
  have size (k : ℕ) (h : k ≤ n+1) : k+1 ≤ (reached es u k).card := by
    induction k with
    | zero => simp [reached]
    | succ k ih =>
      have s := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨reached_step es u k,E k (by omega)⟩)
      have := ih (by omega)
      omega
  have := size n (by omega)
  have b : (reached es u n).card ≤ n := by simpa using card_le_univ (reached es u n)
  omega

theorem reached_path {es : List (Edge n)} {u v : Fin n} {k : ℕ}
    (h : v ∈ reached es u k) :
    Relation.ReflTransGen (fun i j => (i,j) ∈ es) u v := by
  induction k generalizing v with
  | zero =>
    have e : v = u := mem_singleton.mp h
    subst v
    exact .refl
  | succ k ih =>
    rcases mem_discover.mp h with h|⟨w,hw,e⟩
    · exact ih h
    · exact .tail (ih hw) e

theorem path_reached {es : List (Edge n)} {u v : Fin n}
    (h : Relation.ReflTransGen (fun i j => (i,j) ∈ es) u v) : v ∈ reached es u n := by
  induction h with
  | refl =>
    have source (m : ℕ) : u ∈ reached es u m := by
      induction m with
      | zero => simp [reached]
      | succ k ih => exact reached_step es u k ih
    exact source n
  | tail h e ih =>
    rw [reached_saturates es u]
    exact mem_discover.mpr (Or.inr ⟨_,ih,e⟩)

def recover (es : List (Edge n)) (p : Fin n) : Finset (Fin n) × Finset (Fin n) :=
  ((univ.filter fun y => p ∈ reached es y n).erase p,
    (reached es p n).erase p)

theorem recover_correct (D : Tree n) {i : ℕ} (C : CorrectRank D i)
    (A : Key n) (injective : Function.Injective A) :
    let p := (eval A D).1.1
    let es := (eval A D).2.1
    (recover es p).1 = Below A p ∧ (recover es p).2 = univ.filter (fun x => A p < A x) := by
  intro p es
  constructor <;> ext x
  · simp only [recover,mem_erase,mem_filter,mem_univ,true_and,Below]
    constructor
    · rintro ⟨ne,h⟩
      rcases (Relation.reflTransGen_iff_eq_or_transGen.mp (reached_path h)) with eq|e
      · exact False.elim (ne eq.symm)
      · exact (path_iff D C A injective x).1.mp e
    · intro h
      exact ⟨fun e => (ne_of_lt h) (congrArg A e),
        path_reached ((path_iff D C A injective x).1.mpr h).to_reflTransGen⟩
  · simp only [recover,mem_erase,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨ne,h⟩
      rcases (Relation.reflTransGen_iff_eq_or_transGen.mp (reached_path h)) with eq|e
      · exact False.elim (ne eq)
      · exact (path_iff D C A injective x).2.mp e
    · intro h
      exact ⟨fun e => (ne_of_gt h) (congrArg A e),
        path_reached ((path_iff D C A injective x).2.mpr h).to_reflTransGen⟩

end CLRS.OrderStats.Det
