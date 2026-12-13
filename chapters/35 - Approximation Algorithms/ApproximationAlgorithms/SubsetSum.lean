import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CLRS.ApproximationAlgorithms.SubsetSum

def sums : List ℕ → List ℕ
  | [] => [0]
  | x::xs => let a := sums xs; a ++ a.map (x+·)

theorem sums_spec (l : List ℕ) (x : ℕ) :
    x ∈ sums l ↔ ∃ s : List ℕ, s.Sublist l ∧ s.sum = x := by
  induction l generalizing x with
  | nil => simp [sums,eq_comm]
  | cons a l ih =>
    rw [sums,List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨s,hs,rfl⟩ := (ih x).mp h
        exact ⟨s,hs.cons _,rfl⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        obtain ⟨s,hs,rfl⟩ := (ih y).mp hy
        exact ⟨a::s,hs.cons₂ _,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      cases hs with
      | cons _ h => exact Or.inl ((ih _).mpr ⟨_,h,rfl⟩)
      | cons₂ _ h => exact Or.inr (List.mem_map.mpr ⟨_,(ih _).mpr ⟨_,h,rfl⟩,rfl⟩)

def trimAfter (δ : ℚ) (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if (x : ℚ) ≤ (1+δ)*(prev : ℚ) then trimAfter δ prev xs
    else x::trimAfter δ x xs

def trim (δ : ℚ) (l : List ℕ) : List ℕ :=
  match l.mergeSort (fun a b => decide (a ≤ b)) with
  | [] => []
  | x::xs => x::trimAfter δ x xs

theorem trimAfter_sublist (δ : ℚ) (p : ℕ) (l : List ℕ) : (trimAfter δ p l).Sublist l := by
  induction l generalizing p with
  | nil => simp [trimAfter]
  | cons x xs ih =>
    rw [trimAfter]
    split
    · exact (ih p).cons _
    · exact (ih x).cons₂ _

theorem trim_mem (δ : ℚ) (l : List ℕ) {x : ℕ} (h : x ∈ trim δ l) : x ∈ l := by
  unfold trim at h
  have perm := List.mergeSort_perm l (fun a b => decide (a ≤ b))
  split at h
  · contradiction
  · rename_i u us eq
    rw [eq] at perm
    exact perm.mem_iff.mp (((trimAfter_sublist δ u us).cons₂ u).subset h)

theorem trimAfter_approximates (δ : ℚ) (hδ : 0 ≤ δ) (prev : ℕ) (l : List ℕ)
    (ordered : (prev::l).Pairwise (· ≤ ·)) {x : ℕ} (hx : x ∈ prev::l) :
    ∃ y ∈ prev::trimAfter δ prev l, y ≤ x ∧ (x : ℚ) ≤ (1+δ)*y := by
  induction l generalizing prev with
  | nil =>
    have e : x = prev := by simpa using hx
    subst x
    exact ⟨_,by simp,le_rfl,by nlinarith⟩
  | cons u us ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_,by simp,le_rfl,by nlinarith⟩
    · rw [trimAfter]
      split
      · rename_i drop
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨prev,by simp,(List.pairwise_cons.mp ordered).1 _ (by simp),drop⟩
        · have ord : (prev::us).Pairwise (· ≤ ·) :=
            ordered.sublist ((List.Sublist.refl us).cons u |>.cons₂ prev)
          exact ih prev ord (List.mem_cons_of_mem _ hx)
      · obtain ⟨y,hy,le,ap⟩ := ih u (List.pairwise_cons.mp ordered).2 hx
        exact ⟨y,List.mem_cons_of_mem _ hy,le,ap⟩

theorem trim_approximates (δ : ℚ) (hδ : 0 ≤ δ) (l : List ℕ) {x : ℕ} (hx : x ∈ l) :
    ∃ y ∈ trim δ l, y ≤ x ∧ (x : ℚ) ≤ (1+δ)*y := by
  unfold trim
  have perm := List.mergeSort_perm l (fun a b => decide (a ≤ b))
  have inSort := perm.mem_iff.mpr hx
  have ordered := List.sorted_mergeSort' (· ≤ ·) l
  split
  · rename_i eq
    simp [eq] at inSort
  · rename_i u us eq
    rw [eq] at ordered
    exact trimAfter_approximates δ hδ u us ordered (by simpa [eq] using inSort)

/-- Trimming after each merge, then discarding entries above the target. -/
def approximate (δ : ℚ) (target : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | a::as =>
    let l := approximate δ target as
    (trim δ (l ++ l.map (a+·))).filter (· ≤ target)

theorem approximate_feasible (δ : ℚ) (target : ℕ) (l : List ℕ) {x : ℕ}
    (h : x ∈ approximate δ target l) : x ∈ sums l ∧ x ≤ target := by
  induction l generalizing x with
  | nil => have : x=0 := by simpa [approximate] using h
           simp [this,sums]
  | cons a l ih =>
    simp only [approximate,List.mem_filter,decide_eq_true_eq] at h
    refine ⟨?_,h.2⟩
    rw [sums,List.mem_append]
    rcases List.mem_append.mp (trim_mem δ _ h.1) with m | m
    · exact Or.inl (ih m).1
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      exact Or.inr (List.mem_map.mpr ⟨y,(ih hy).1,rfl⟩)

theorem approximate_ratio (δ : ℚ) (hδ : 0 ≤ δ) (target : ℕ) (l : List ℕ) {x : ℕ}
    (hx : x ∈ sums l) (cap : x ≤ target) :
    ∃ y ∈ approximate δ target l, y ≤ x ∧ (x : ℚ) ≤ (1+δ)^l.length*y := by
  induction l generalizing x with
  | nil =>
    have : x=0 := by simpa [sums] using hx
    subst x
    simp [approximate]
  | cons a l ih =>
    have lift {z : ℕ} (hz : z ∈ sums l) (zx : z ≤ x) (eq : x=z ∨ x=a+z) :
        ∃ y ∈ approximate δ target l ++ (approximate δ target l).map (a+·),
          y ≤ x ∧ (x : ℚ) ≤ (1+δ)^l.length*y := by
      obtain ⟨y,hy,le,ratio⟩ := ih hz (zx.trans cap)
      rcases eq with rfl | rfl
      · exact ⟨y,List.mem_append_left _ hy,le,ratio⟩
      · refine ⟨a+y,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),by omega,?_⟩
        push_cast
        have pow : (1 : ℚ) ≤ (1+δ)^l.length := one_le_pow₀ (by linarith)
        have b := mul_le_mul_of_nonneg_right pow (Nat.cast_nonneg a : (0 : ℚ) ≤ a)
        nlinarith
    have choose' : ∃ y ∈ approximate δ target l ++ (approximate δ target l).map (a+·),
        y ≤ x ∧ (x : ℚ) ≤ (1+δ)^l.length*y := by
      rw [sums,List.mem_append] at hx
      rcases hx with hx | hx
      · exact lift hx le_rfl (Or.inl rfl)
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        exact lift hz (by omega) (Or.inr rfl)
    obtain ⟨u,hu,le,approx⟩ := choose'
    obtain ⟨y,hy,ly,ay⟩ := trim_approximates δ hδ _ hu
    refine ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true (ly.trans (le.trans cap))⟩,ly.trans le,?_⟩
    have nonneg : 0 ≤ (1+δ)^l.length := by positivity
    have b := mul_le_mul_of_nonneg_left ay nonneg
    exact approx.trans (by simpa [pow_succ,mul_assoc] using b)

theorem power_budget (δ : ℚ) (hδ : 0 ≤ δ) (n : ℕ) :
    (1+δ)^n*(1-(n : ℚ)*δ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    have h : (1+δ)*(1-((n : ℚ)+1)*δ) ≤ 1-(n : ℚ)*δ := by
      have n0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℚ)+1) (sq_nonneg δ)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ih

def delta (ε : ℚ) (n : ℕ) : ℚ := ε/(2*max 1 n : ℕ)

theorem delta_nonneg {ε : ℚ} (h : 0 ≤ ε) (n : ℕ) : 0 ≤ delta ε n := by
  exact div_nonneg h (by positivity)

theorem epsilon_power (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    (1+delta ε n)^n ≤ 1+ε := by
  cases n with
  | zero => simp; linarith
  | succ n =>
    have nz : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have nd : ((n+1 : ℕ) : ℚ)*delta ε (n+1) = ε/2 := by
      simp only [delta,max_eq_right (show 1 ≤ n+1 by omega),Nat.cast_mul,Nat.cast_ofNat]
      field_simp [nz]
      ring
    have hb := power_budget _ (delta_nonneg h0 (n+1)) (n+1)
    rw [nd] at hb
    have p : 0 < 1-ε/2 := by linarith
    have e : 1 ≤ (1+ε)*(1-ε/2) := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    exact (mul_le_mul_right p).mp (hb.trans e)

def solve (ε : ℚ) (t : ℕ) (l : List ℕ) : ℕ :=
  (approximate (delta ε l.length) t l).foldl max 0

private theorem fold_upper (xs : List ℕ) (a : ℕ) {x : ℕ} (h : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · have stay : ∀ (l : List ℕ) (z : ℕ), z ≤ l.foldl max z := by
        intro l
        induction l with
        | nil => simp
        | cons b bs ih =>
          intro z
          exact (le_max_left z b).trans (ih _)
      exact (le_max_right a x).trans (stay ys _)
    · exact ih _ h

private theorem fold_comes_from (xs : List ℕ) (a : ℕ) :
    xs.foldl max a = a ∨ xs.foldl max a ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (max a y) with same | tail
    · by_cases order : a ≤ y
      · exact Or.inr (by rw [same,max_eq_right order]; simp)
      · exact Or.inl (same.trans (max_eq_left (le_of_not_ge order)))
    · exact Or.inr (List.mem_cons_of_mem _ tail)

theorem solve_feasible (ε : ℚ) (t : ℕ) (l : List ℕ) :
    solve ε t l ∈ sums l ∧ solve ε t l ≤ t := by
  unfold solve
  rcases fold_comes_from (approximate (delta ε l.length) t l) 0 with z | inList
  · rw [z]
    exact ⟨(sums_spec l 0).mpr ⟨[],List.nil_sublist _,rfl⟩,Nat.zero_le _⟩
  · exact approximate_feasible _ _ _ inList

theorem solve_ratio (ε : ℚ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : ℕ) (l : List ℕ)
    {x : ℕ} (hx : x ∈ sums l) (ht : x ≤ t) :
    (x : ℚ) ≤ (1+ε)*solve ε t l := by
  obtain ⟨y,hy,_,h⟩ := approximate_ratio _ (delta_nonneg h0 _) t l hx ht
  have b : y ≤ solve ε t l := fold_upper _ _ hy
  exact h.trans (mul_le_mul (epsilon_power ε h0 h1 _) (by exact_mod_cast b)
    (Nat.cast_nonneg _) (by linarith))

end CLRS.ApproximationAlgorithms.SubsetSum
