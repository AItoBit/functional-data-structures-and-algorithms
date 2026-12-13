import StringMatching.Repetition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CLRS.StringMatching.Repetition

variable {α : Type}

theorem wordPower_get (u : List α) (r i : ℕ) (h : i < r*u.length) :
    (wordPower u r)[i]? = u[i % u.length]? := by
  induction r generalizing i with
  | zero => simp at h
  | succ r ih =>
    rw [wordPower]
    by_cases small : i < r*u.length
    · rw [List.getElem?_append_left (by simpa using small)]
      exact ih i small
    · have h' : r*u.length ≤ i := Nat.le_of_not_gt small
      rw [List.getElem?_append_right (by simpa using h')]
      congr 1
      rw [length_wordPower]
      have b : i-r*u.length < u.length := by rw [Nat.succ_mul] at h; omega
      calc
        i-r*u.length = (i-r*u.length) % u.length := (Nat.mod_eq_of_lt b).symm
        _ = ((i-r*u.length)+r*u.length) % u.length := (Nat.add_mul_mod_self_right _ _ _).symm
        _ = i % u.length := by rw [Nat.sub_add_cancel h']

abbrev Word (n : ℕ) := Fin n → Bool

/-- The first k*d bits are a repetition of their first d bits. -/
def PeriodicPrefix {n : ℕ} (a : Word n) (k d : ℕ) (hd : 0 < d) (fits : k*d ≤ n) : Prop :=
  ∀ i : Fin (k*d), a ⟨i.val,i.isLt.trans_le fits⟩ =
    a ⟨i.val%d,(Nat.mod_lt _ hd).trans_le (by
      have kp : 0 < k := by
        have ki := i.isLt
        by_cases z : k = 0
        · simp [z] at ki
        · exact Nat.pos_of_ne_zero z
      exact (Nat.le_mul_of_pos_left _ kp).trans fits)⟩

/-- Fixing the head block and unconstrained suffix determines a periodic word. -/
theorem periodic_prefix_count {n k d : ℕ} (hk : 0 < k) (hd : 0 < d) (fits : k*d ≤ n)
    [Fintype {a : Word n // PeriodicPrefix a k d hd fits}] :
    Fintype.card {a : Word n // PeriodicPrefix a k d hd fits} ≤ 2^d * 2^(n-k*d) := by
  have dn : d ≤ n := (Nat.le_mul_of_pos_left _ hk).trans fits
  let encode : {a : Word n // PeriodicPrefix a k d hd fits} → (Word d × Word (n-k*d)) :=
    fun a => (fun i => a.val ⟨i.val,i.isLt.trans_le dn⟩,
              fun i => a.val ⟨k*d+i.val,by have := i.isLt; omega⟩)
  have injective : Function.Injective encode := by
    intro a b eq
    apply Subtype.ext
    funext j
    by_cases lo : j.val < k*d
    · have hx := congrFun (congrArg Prod.fst eq) (⟨j.val%d,Nat.mod_lt _ hd⟩ : Fin d)
      exact (a.property ⟨j.val,lo⟩).trans (hx.trans (b.property ⟨j.val,lo⟩).symm)
    · let i : Fin (n-k*d) := ⟨j.val-k*d,by have := j.isLt; omega⟩
      have hx := congrFun (congrArg Prod.snd eq) i
      have index : (⟨k*d+i.val,by have := i.isLt; omega⟩ : Fin n) = j := by
        apply Fin.ext
        dsimp [i]
        omega
      change a.val ⟨k*d+i.val,_⟩ = b.val ⟨k*d+i.val,_⟩ at hx
      rwa [index] at hx
  have count := Fintype.card_le_of_injective encode injective
  simpa [Word, Fintype.card_prod, Fintype.card_fun] using count

/-- A large repetition factor supplies a fixed block length whose first k copies fit. -/
theorem maximum_factor_periodic {n k : ℕ} (a : Word n) (hk : 0 < k)
    (tail : k ≤ maximumFactor (List.ofFn a)) :
    ∃ (d : ℕ) (hd : 0 < d) (fits : k*d ≤ n), PeriodicPrefix a k d hd fits := by
  let p := List.ofFn a
  obtain ⟨j,jp,jn,hj⟩ := maximumFactor_attained p (hk.trans_le tail)
  have size : (p.take j).length = j := by simp [Nat.min_eq_left jn]
  have np : p.take j ≠ [] := by
    intro e
    simpa [e] using (show 0<(p.take j).length by omega)
  obtain ⟨u,un,ur,eq⟩ := (factor_exact (p.take j) np).1
  let d := u.length
  have hd : 0 < d := List.length_pos_iff.mpr un
  let r := factor (p.take j)
  have kr : k ≤ r := by simpa [p,hj,factorPrefix,r] using tail
  have jr : j = r*d := by
    rw [← size,eq,length_wordPower]
  have kn : k*d ≤ j := by rw [jr]; exact Nat.mul_le_mul_right d kr
  have jbound : j ≤ n := by simpa [p] using jn
  refine ⟨d,hd,kn.trans jbound,?_⟩
  intro i
  have il : i.val < j := i.isLt.trans_le kn
  have dl : i.val % d < j := by
    have d_le_j : d ≤ j := by rw [jr]; exact Nat.le_mul_of_pos_left _ ur
    exact (Nat.mod_lt _ hd).trans_le d_le_j
  have same {z : ℕ} (hz : z < j) : p[z]? = u[z%d]? := by
    rw [← List.getElem?_take_of_lt hz,eq]
    exact wordPower_get u _ _ (by change z < r*d; rwa [← jr])
  have first := same il
  have next := same dl
  rw [Nat.mod_mod] at next
  have eq' := first.trans next.symm
  simp only [p,List.getElem?_ofFn,dif_pos (il.trans_le jbound),dif_pos (dl.trans_le jbound),
    Option.some.injEq] at eq'
  exact eq'

noncomputable def periodicEvent (n k d : ℕ) : Finset (Word n) := by
  classical
  exact if hd : 0 < d then
    if fits : k*d ≤ n then Finset.univ.filter (fun a => PeriodicPrefix a k d hd fits)
    else ∅
  else ∅

def tailEvent (n k : ℕ) : Finset (Word n) :=
  Finset.univ.filter (fun a => k ≤ maximumFactor (List.ofFn a))

theorem tailEvent_subset (n k : ℕ) (hk : 0 < k) :
    tailEvent n k ⊆ (Finset.range (n+1)).biUnion (periodicEvent n k) := by
  classical
  intro a ha
  have large := (Finset.mem_filter.mp ha).2
  obtain ⟨d,hd,fits,per⟩ := maximum_factor_periodic a hk large
  have dn := (Nat.le_mul_of_pos_left d hk).trans fits
  exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),
    by simp [periodicEvent,hd,fits,per]⟩

theorem tail_card_union_bound (n k : ℕ) (hk : 0 < k) :
    (tailEvent n k).card ≤ ∑ d ∈ Finset.range (n+1),
      if 0 < d ∧ k*d ≤ n then 2^d * 2^(n-k*d) else 0 := by
  classical
  refine (Finset.card_le_card (tailEvent_subset n k hk)).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_))
  by_cases hd : 0 < d
  · by_cases hf : k*d ≤ n
    · simpa [periodicEvent,hd,hf,Fintype.card_subtype] using periodic_prefix_count hk hd hf
    · simp [periodicEvent,hd,hf]
  · simp [periodicEvent,hd]

private theorem geometric_half_sum (n : ℕ) :
    ∑ d ∈ Finset.range n, ((1/2 : ℚ)^d) = 2-2*(1/2)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

private theorem fixed_density {n k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (fits : k*d ≤ n) :
    ((2 : ℚ)^d * 2^(n-k*d)) / 2^n ≤ (1/2 : ℚ)^((k-1)+(d-1)) := by
  have split : (k-1)*d+d = k*d := by
    calc
      _ = ((k-1)+1)*d := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by congr 1; omega
  have parts : d+(n-k*d)+((k-1)*d) = n := by omega
  have den : (2 : ℚ)^n = 2^d * 2^(n-k*d) * 2^((k-1)*d) := by
    nth_rw 1 [← parts]
    rw [pow_add,pow_add]
  have ratio : ((2 : ℚ)^d * 2^(n-k*d)) / 2^n = (1/2 : ℚ)^((k-1)*d) := by
    rw [den,div_pow]
    field_simp
  rw [ratio]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have ex : (k-1)*(d-1)+(k-1) = (k-1)*d := by
    calc
      _ = (k-1)*((d-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by congr 1; omega
  have le : d-1 ≤ (k-1)*(d-1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem tail_density_bound (n k : ℕ) (hk : 2 ≤ k) :
    ((tailEvent n k).card : ℚ) / 2^n ≤ 2*(1/2 : ℚ)^(k-1) := by
  have card := tail_card_union_bound n k (by omega)
  have norm : (0 : ℚ) < 2^n := by positivity
  have main := div_le_div_of_nonneg_right
    (show ((tailEvent n k).card : ℚ) ≤ ((∑ d ∈ Finset.range (n+1),
      if 0 < d ∧ k*d ≤ n then 2^d * 2^(n-k*d) else 0 : ℕ) : ℚ) by exact_mod_cast card) norm.le
  push_cast at main
  rw [Finset.sum_div,Finset.sum_range_succ'] at main
  simp only [Nat.lt_irrefl, false_and, if_false, zero_div, add_zero] at main
  refine main.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range n, (1/2 : ℚ)^((k-1)+j) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i h
        simpa using fixed_density hk h.1 h.2
      · rw [zero_div]
        positivity
    _ = (1/2 : ℚ)^(k-1) * (2-2*(1/2)^n) := by
      simp_rw [pow_add]
      rw [← Finset.mul_sum,geometric_half_sum]
    _ ≤ _ := by
      have b : 2-2*(1/2 : ℚ)^n ≤ 2 := by
        have : (0 : ℚ) ≤ (1/2)^n := by positivity
        linarith
      exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (1/2 : ℚ)^(k-1))).trans_eq (mul_comm _ _)

private theorem maxFactor_le_length [DecidableEq α] (p : List α) :
    maximumFactor p ≤ p.length := by
  by_cases pos : 0 < maximumFactor p
  · obtain ⟨j,hj,len,eq⟩ := maximumFactor_attained p pos
    have plen : (p.take j).length = j := by simp [Nat.min_eq_left len]
    have np : p.take j ≠ [] := by intro n; rw [n] at plen; simp at plen; omega
    obtain ⟨u,hu,_,he⟩ := (factor_exact (p.take j) np).1
    have jEq : j = factorPrefix p j * u.length := by
      simpa only [plen,length_wordPower,factorPrefix] using congrArg List.length he
    rw [eq]
    exact (Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hu)).trans (jEq ▸ len)
  · omega

private theorem factor_layer (n : ℕ) (a : Word n) :
    (maximumFactor (List.ofFn a) : ℚ) = ∑ j ∈ Finset.range n,
      if j+1 ≤ maximumFactor (List.ofFn a) then (1:ℚ) else 0 := by
  let m := maximumFactor (List.ofFn a)
  have size : m ≤ n := by simpa [m] using maxFactor_le_length (List.ofFn a)
  have rangeEq : (Finset.range n).filter (fun j => j+1 ≤ m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  change (m : ℚ) = _
  rw [← Finset.sum_filter,rangeEq]
  simp

/-- Under the uniform distribution on n binary digits, the expected maximum
repetition factor of a prefix is at most three, independently of n. -/
theorem expected_maximumFactor (n : ℕ) :
    (∑ a : Word n, (maximumFactor (List.ofFn a) : ℚ)) / 2^n ≤ 3 := by
  have layers : (∑ a : Word n, (maximumFactor (List.ofFn a) : ℚ)) =
      ∑ j ∈ Finset.range n, ((tailEvent n (j+1)).card : ℚ) := by
    simp_rw [factor_layer n]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter]
    simp [tailEvent]
  rw [layers,Finset.sum_div]
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Finset.sum_range_succ']
    have one : ((tailEvent (n+1) (0+1)).card : ℚ) / 2^(n+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [one_mul]
      have count : (tailEvent (n+1) (0+1)).card ≤ 2^(n+1) := by
        simpa [tailEvent,Word,Fintype.card_fun] using
          (Finset.card_filter_le (Finset.univ : Finset (Word (n+1))) (fun a =>
            0+1 ≤ maximumFactor (List.ofFn a)))
      exact_mod_cast count
    have others : ∑ j ∈ Finset.range n, ((tailEvent (n+1) (j+1+1)).card : ℚ) / 2^(n+1) ≤ 2 := by
      calc
        _ ≤ ∑ j ∈ Finset.range n, (1/2 : ℚ)^j := by
          apply Finset.sum_le_sum
          intro j _
          have estimate := tail_density_bound (n+1) (j+1+1) (by omega)
          have weight : 2 * (1/2 : ℚ)^(j+1+1-1) = (1/2)^j := by
            rw [show j+1+1-1 = j+1 by omega,pow_succ]
            ring
          exact estimate.trans_eq weight
        _ ≤ 2 := by
          rw [geometric_half_sum]
          have : (0 : ℚ) ≤ (1/2)^n := by positivity
          linarith
    linarith

end CLRS.StringMatching.Repetition
