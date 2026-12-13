import Heap.DaryPerm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

namespace CLRS.Heap.Dary

variable {α : Type*} [LinearOrder α]
omit [LinearOrder α] in
/-- Every permutation supported on the active interval induces a
permutation of the actual list of keys. -/
theorem Rearranges.keys {n : ℕ} {A B : ℕ → α} (h : Rearranges n A B) :
    (List.ofFn (fun j : Fin n => B j.val)).Perm (List.ofFn (fun j : Fin n => A j.val)) := by
  obtain ⟨σ,he,hf⟩ := h
  let f (i : Fin n) : Fin n := ⟨σ i.val, by
    by_contra! hσ
    have e := σ.injective (hf (σ i.val) hσ).symm
    omega⟩
  have hf' : Function.Injective f :=
    fun i j h => Fin.ext (σ.injective (congrArg Fin.val h))
  let p := Equiv.ofBijective f ⟨hf',Finite.surjective_of_injective hf'⟩
  have e := Equiv.Perm.ofFn_comp_perm p (fun i => A i.val)
  convert e using 2
  funext j
  exact he j.val

def height (d n : ℕ) := depth d (n-1)

theorem height_eq {d n : ℕ} (hd : 1 < d) :
    height d n = Nat.log d ((d-1)*(n-1)+1) := depth_log hd _

theorem height_bounds {d n i : ℕ} (hd : 0 < d) (hi : i < n) :
    depth d i ≤ height d n := depth_mono hd (by omega)

theorem insert_spec {d n : ℕ} (A : ℕ → α) (h : IsHeap d n A) (key : α) :
    IsHeap d (n+1) (insert d n A key).1 ∧
    Rearranges (n+1) (Function.update A n key) (insert d n A key).1 ∧
    (insert d n A key).2 ≤ height d (n+1) := by
  refine ⟨insert_correct h key,up_perm d _ _ _ (by omega),?_⟩
  simpa [height,insert] using up_bound d (Function.update A n key) n

theorem increase_spec {d n i : ℕ} (A : ℕ → α) (h : IsHeap d n A)
    (hd : 0 < d) (hin : i < n) (key : α) (hk : A i ≤ key) :
    ∃ B t, increase d n i A key = some (B,t) ∧ IsHeap d n B ∧
      Rearranges n (Function.update A i key) B ∧ t ≤ height d n := by
  obtain ⟨B,t,hb,hh,ht⟩ := increase_correct h hin key hk
  have he : some (up d (Function.update A i key) i) = some (B,t) := by
    simpa [increase,hin,hk] using hb
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (Option.some.inj he)
  exact ⟨_,_,hb,hh,up_perm d n i _ hin,ht.trans (height_bounds hd hin)⟩

theorem extract_spec {d n : ℕ} (A : ℕ → α) (hd : 1 < d) (h : IsHeap d (n+1) A) :
    ∃ B t, extract d (n+1) A = some (A 0,B,t) ∧
      (∀ j < n+1, A j ≤ A 0) ∧ IsHeap d n B ∧
      Rearranges (n+1) A (Function.update B n (A 0)) ∧
      d*(t+1) ≤ d*(height d (n+1)+1) := by
  obtain ⟨B,t,he,hh⟩ := extract_correct (show 0 < d by omega) (Nat.succ_pos n) h
  have hh' : IsHeap d n B := by simpa using hh
  refine ⟨B,t,he,root_max h,hh',extract_perm d n A he,?_⟩
  rw [height_eq hd]
  exact extract_scans hd he

open Real Asymptotics Filter

/-- Count a loop and its terminal comparison once per insertion, as
well as every upward move. The increasing input attains the upper cost. -/
def worstCost (n : ℕ) : ℕ := n + pathSum 2 n

theorem buildBy_worst_cost (n : ℕ) :
    IsGreatest (Set.range fun A : ℕ → ℕ => n + (buildBy 2 A n).2) (worstCost n) :=
  ⟨⟨id,by simp [worstCost,(buildBy_increasing 2 n).1]⟩,
    by rintro x ⟨A,rfl⟩; exact Nat.add_le_add_left (buildBy_upper _ A n) n⟩

theorem log_compare {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ logb 2 n ∧ logb 2 n ≤ (Nat.log 2 n : ℝ)+1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlo : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hhi : (n:ℝ) < (2:ℝ)^((Nat.log 2 n).succ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hb : (1:ℝ) < 2 := by norm_num
  have a := logb_le_logb_of_le hb (by positivity) hlo
  have b := logb_le_logb_of_le hb hp hhi.le
  rw [logb_pow,logb_self_eq_one hb,mul_one] at a b
  exact ⟨a,by simpa using b⟩

theorem buildBy_theta :
    (fun n : ℕ => (worstCost n : ℝ)) =Θ[atTop] (fun n => (n:ℝ)*logb 2 n) := by
  have bounds : ∀ᶠ n : ℕ in atTop,
      ‖(worstCost n : ℝ)‖ ≤ 2 * ‖(n:ℝ)*logb 2 n‖ ∧
      ‖(n:ℝ)*logb 2 n‖ ≤ 8 * ‖(worstCost n : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨a,b⟩ := log_compare (n:=n) (by omega)
    obtain ⟨c,e⟩ := binary_worst_bounds hn
    have cr : (n:ℝ)*(Nat.log 2 n:ℝ) ≤ 4*(pathSum 2 n:ℝ) := by exact_mod_cast c
    have er : (pathSum 2 n:ℝ) ≤ (n:ℝ)*(Nat.log 2 n:ℝ) := by exact_mod_cast e
    have l : (1:ℝ) ≤ (Nat.log 2 n:ℝ) := by
      exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (x:=1) (by omega : (2:ℕ)^1 ≤ n))
    have hn' : 0 ≤ (n:ℝ) := by positivity
    have hlog : 0 ≤ logb 2 n := by linarith
    simp only [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+(pathSum 2 n:ℝ)),
      Real.norm_of_nonneg (mul_nonneg hn' hlog),worstCost,Nat.cast_add]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a hn',mul_le_mul_of_nonneg_left (l.trans a) hn']
    · nlinarith [mul_le_mul_of_nonneg_left b hn',mul_le_mul_of_nonneg_left l hn']
  exact ⟨IsBigO.of_bound 2 (bounds.mono fun _ h => h.1),
    IsBigO.of_bound 8 (bounds.mono fun _ h => h.2)⟩

end CLRS.Heap.Dary
