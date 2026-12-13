import Linear.AverageLower
import Linear.Lower

/-! # Counting possible outputs of a k-sorting comparison tree
For each output permutation, specify the lane of every rank. Each lane
is ordered, so these labels uniquely determine the input. -/
namespace CLRS.Linear.Average
open Finset Lower Real Filter Asymptotics

def tag {n k : ℕ} (hk : 0 < k) (p σ : Order n) (x : Fin n) : Fin k :=
  ⟨(σ.symm (p.symm x)).val % k, Nat.mod_lt _ hk⟩

private theorem lane_val {n k : ℕ} (hk : 0 < k) (p σ : Order n) (r : Fin k) (x : Fin n) :
    x ∈ List.ofFn (lane hk (p ∘ σ) r) ↔ tag hk p σ x = r := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := List.mem_ofFn.mp h
    have H : lanes n k hk (σ.symm (p.symm x)) = ⟨r,j⟩ := by
      rw [← e]
      simp [lane]
    exact congrArg Sigma.fst H
  · intro h
    let i := σ.symm (p.symm x)
    have E : ((lanes n k hk) i).1 = r := h
    let j := ((lanes n k hk) i).2
    have H : HEq (E ▸ j : Fin (laneLength n k r.val)) j := by cases E; rfl
    have S : (⟨r, E ▸ j⟩ : Σ r : Fin k, Fin (laneLength n k r.val)) = lanes n k hk i :=
      Sigma.ext E.symm H
    refine List.mem_ofFn.mpr ⟨E ▸ j,?_⟩
    simp [lane,S,i]

def ranks {n : ℕ} (p σ : Order n) : Fin n → ℕ := fun i => (p (σ i)).val

private theorem lane_ord {n k : ℕ} (hk : 0 < k) {p σ : Order n}
    (h : KSorted (indexed (ranks p σ)) n k) (r : Fin k) :
    Monotone (lane hk (p ∘ σ) r) :=
  fun _ _ e => ((stride_iff hk _).mp h r) e

theorem tag_injective {n k : ℕ} (hk : 0 < k) (σ : Order n) {p q : Order n}
    (hp : KSorted (indexed (ranks p σ)) n k)
    (hq : KSorted (indexed (ranks q σ)) n k)
    (he : tag hk p σ = tag hk q σ) : p = q := by
  have lane_eq (r : Fin k) : lane hk (p ∘ σ) r = lane hk (q ∘ σ) r := by
    let a := lane hk (p ∘ σ) r
    let b := lane hk (q ∘ σ) r
    have inj (v : Order n) : Function.Injective (lane hk (v ∘ σ) r) := by
      intro i j e
      have E := (lanes n k hk).symm.injective (σ.injective (v.injective e))
      cases E
      rfl
    have P : (List.ofFn a).Perm (List.ofFn b) := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective (inj p))
        (List.nodup_ofFn_ofInjective (inj q))).2
      intro x
      exact (lane_val hk p σ r x).trans (he ▸ (lane_val hk q σ r x).symm)
    have E := List.eq_of_perm_of_sorted (r:=(· ≤ ·)) P
      (List.pairwise_ofFn.mpr (fun _ _ h => (stride_iff hk _).mp hp r h.le))
      (List.pairwise_ofFn.mpr (fun _ _ h => (stride_iff hk _).mp hq r h.le))
    exact List.ofFn_injective E
  ext i
  let loc := lanes n k hk (σ.symm i)
  have f := congrFun (lane_eq loc.1) loc.2
  exact congrArg Fin.val (by simpa [lane,loc] using f : p i = q i)

theorem ksort_capacity {n k : ℕ} (hk : 0 < k) (D : Tree n) (h : ℕ)
    (H : ∀ p : Order n, let value := fun i => (p i).val
      KSorted (indexed (ranks p (eval value D).1)) n k ∧ (eval value D).2 ≤ h) :
    n.factorial ≤ 2^h * k^n := by
  let encode (p : Order n) : {σ // σ ∈ accessible D h} × (Fin n → Fin k) :=
    let σ := (eval (fun i => (p i).val) D).1
    (⟨σ,mem _ D h (H p).2⟩,tag hk p σ)
  have hi : Function.Injective encode := by
    intro p q eq
    have E := congrArg (fun z : {σ // σ ∈ accessible D h} × (Fin n → Fin k) => z.1.val) eq
    have F := congrArg Prod.snd eq
    dsimp [encode] at E F
    exact tag_injective hk _ (H p).1 (E ▸ (H q).1) (E ▸ F)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (capacity D h))
  have J := Fintype.card_le_of_injective encode hi
  simpa [Order,Fintype.card_perm,Fintype.card_prod,Fintype.card_subtype,Fintype.card_fun] using J

theorem ksort_lower (k : ℕ) (hk : 0 < k) (D : ∀ n : ℕ, Tree n) (h : ℕ → ℕ)
    (H : ∀ (n : ℕ) (p : Order n), let value := fun i => (p i).val
      KSorted (indexed (ranks p (eval value (D n)).1)) n k ∧ (eval value (D n)).2 ≤ h n) :
    (fun n : ℕ => (n:ℝ)*logb 2 n) =O[atTop] (fun n => (h n:ℝ)) := by
  apply lower_transfer _ k (show (0:ℝ) < 1/6 by norm_num)
  filter_upwards [eventually_ge_atTop 9] with n hn
  have hc : (n.factorial:ℝ) ≤ (2:ℝ)^h n * (k:ℝ)^n := by exact_mod_cast ksort_capacity hk (D n) (h n) (H n)
  have hlog := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hc
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  rw [logb_mul (by positivity) (pow_ne_zero _ kp.ne'),logb_pow,logb_pow,
    logb_self_eq_one (by norm_num),mul_one] at hlog
  have ub := logb_le_logb_of_le (b:=2) (by norm_num) kp
    (show (k:ℝ) ≤ (2:ℝ)^Nat.clog 2 k by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at ub
  have hu := mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith [information n hn]

end CLRS.Linear.Average
