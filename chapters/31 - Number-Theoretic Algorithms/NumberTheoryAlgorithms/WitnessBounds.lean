import NumberTheoryAlgorithms.Primality
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Ker

open Finset
namespace CLRS.NumberTheoryAlgorithms

theorem proper_subgroup_half {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {bad : G} (hbad : bad ∉ H) :
    2 * Fintype.card H ≤ Fintype.card G := by
  have p := Subgroup.card_subgroup_dvd_card H
  simp only [Nat.card_eq_fintype_card] at p
  have strict : Fintype.card H < Fintype.card G :=
    Fintype.card_lt_of_injective_of_not_mem (fun x : H => (x : G)) Subtype.val_injective
      (show bad ∉ Set.range (fun x : H => (x : G)) by
        rintro ⟨⟨b,hb⟩,rfl⟩
        exact hbad hb)
  obtain ⟨k,hk⟩ := p
  have hk2 : 2 ≤ k := by
    by_contra no
    have e : k = 0 ∨ k = 1 := by omega
    rcases e with rfl | rfl <;> simp_all
  rw [hk,mul_comm]
  exact Nat.mul_le_mul_left _ hk2

/-- All legal bases which pass the strong witness test. -/
def passingBases (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun a => !millerWitness n a

theorem passing_into_subgroup {n : ℕ} (hn : 1 < n) (H : Subgroup (ZMod n)ˣ)
    [Fintype (ZMod n)ˣ] [Fintype H] (bad : (ZMod n)ˣ) (hb : bad ∉ H)
    (passes : ∀ a : ℕ, a ∈ passingBases n → ∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∈ H) :
    2 * (passingBases n).card ≤ n - 1 := by
  classical
  have units (a : ↥(passingBases n)) : IsUnit ((a.val : ℕ) : ZMod n) :=
    nonwitness_unit hn (by simpa using (Finset.mem_filter.mp a.property).2)
  let f (a : ↥(passingBases n)) : H :=
    ⟨(units a).unit,passes a a.property (units a).unit (units a).unit_spec⟩
  have inj : Function.Injective f := by
    intro a b eq
    have he := congrArg (fun u : H => ((u : (ZMod n)ˣ) : ZMod n)) eq
    change (↑(units a).unit : ZMod n) = ↑(units b).unit at he
    rw [(units a).unit_spec,(units b).unit_spec,ZMod.natCast_eq_natCast_iff'] at he
    have ha := (Finset.mem_Ico.mp (Finset.mem_filter.mp a.property).1).2
    have hb' := (Finset.mem_Ico.mp (Finset.mem_filter.mp b.property).1).2
    rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb'] at he
    exact Subtype.ext he
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at c
  exact ((Nat.mul_le_mul_left _ c).trans (proper_subgroup_half H hb)).trans
    (Nat.card_units_zmod_lt_sub_one hn)

/-- The chapter's density bound in the non-Carmichael case, by the
proper kernel of the (n−1)st-power homomorphism on the unit group. -/
theorem passing_non_carmichael_half {n : ℕ} (hn : 1 < n) [Fintype (ZMod n)ˣ]
    (bad : (ZMod n)ˣ) (hbad : (bad : ZMod n) ^ (n-1) ≠ 1) :
    2 * (passingBases n).card ≤ n - 1 := by
  classical
  let hom : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom (n-1)
  apply passing_into_subgroup hn hom.ker bad
  · intro hm
    have eq := MonoidHom.mem_ker.mp hm
    exact hbad (congrArg Units.val eq)
  · intro a ha u eq
    have fail : millerWitness n a = false := by simpa using (Finset.mem_filter.mp ha).2
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change (u : ZMod n) ^ (n-1) = 1
    rw [eq]
    exact nonwitness_fermat fail

private theorem sqzero_pow {R : Type} [CommRing R] (x : R) (h : x*x = 0) (k : ℕ) :
    (1+x)^k = 1 + (k : R)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    calc
      _ = 1 + ((k : R)+1)*x + (k : R)*(x*x) := by ring
      _ = _ := by rw [h,mul_zero,add_zero]

/-- A square divisor gives a unit violating the Fermat condition. -/
theorem square_divisor_fermat {n p : ℕ} (hn : 1 < n) (hp : 1 < p)
    (divides : p*p ∣ n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n)^(n-1) ≠ 1 := by
  obtain ⟨k,eq⟩ := divides
  have hk : 0 < k := by
    by_contra z
    have e : k = 0 := by omega
    simp [e] at eq
    omega
  let x : ZMod n := (p*k : ℕ)
  have xp : 0 < p*k := Nat.mul_pos (by omega) hk
  have xl : p*k < n := by
    rw [eq,mul_assoc]
    simpa using lt_mul_of_one_lt_left xp hp
  have nz : x ≠ 0 := fun h =>
    (not_le_of_gt xl) (Nat.le_of_dvd xp ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h))
  have square : x*x = 0 := by
    change ((p*k : ℕ) : ZMod n)*((p*k : ℕ) : ZMod n) = 0
    rw [← Nat.cast_mul,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact ⟨k,by rw [eq]; ring⟩
  let u : (ZMod n)ˣ :=
    ⟨1+x,1-x,by linear_combination -square,by linear_combination -square⟩
  refine ⟨u,?_⟩
  change (1+x)^(n-1) ≠ 1
  rw [sqzero_pow x square]
  have cast : ((n-1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega),ZMod.natCast_self, Nat.cast_one,zero_sub]
  rw [cast,neg_mul,one_mul]
  simpa

/-- Units with e-th power equal to either sign of one. -/
def signSubgroup (n e : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {u | (u : ZMod n)^e = 1 ∨ (u : ZMod n)^e = -1}
  one_mem' := Or.inl (by simp)
  mul_mem' {u v} hu hv := by
    change ((u : ZMod n)*(v : ZMod n)) ^ e = 1 ∨
      ((u : ZMod n)*(v : ZMod n)) ^ e = -1
    rw [mul_pow]
    rcases hu with hu|hu <;> rcases hv with hv|hv <;> simp [hu,hv]
  inv_mem' {u} hu := by
    have w : (↑(u⁻¹) : ZMod n)^e * (u : ZMod n)^e = 1 := by
      rw [← mul_pow,← Units.val_mul,inv_mul_cancel,Units.val_one,one_pow]
    change (↑(u⁻¹) : ZMod n)^e = 1 ∨ (↑(u⁻¹) : ZMod n)^e = -1
    rcases hu with hu|hu
    · left
      simpa [hu] using w
    · right
      rw [hu,mul_neg_one] at w
      simpa using congrArg (fun z : ZMod n => -z) w

private theorem unit_mixed_sign {p q e : ℕ} (hp : 2 < p) (hq : 2 < q)
    (coprime : p.Coprime q) (u : (ZMod (p*q))ˣ)
    (sign : (u : ZMod (p*q))^e = -1) :
    ∃ a : (ZMod (p*q))ˣ, a ∉ signSubgroup (p*q) e := by
  let F := ZMod.chineseRemainder coprime
  let r := (F (u : ZMod (p*q))).1
  let r' := (F (↑(u⁻¹) : ZMod (p*q))).1
  have rr' : r*r' = 1 := by
    change (F (u : ZMod (p*q))).1 * (F (↑(u⁻¹) : ZMod (p*q))).1 = _
    have w : (u : ZMod (p*q)) * (↑(u⁻¹) : ZMod (p*q)) = 1 := by simp [← Units.val_mul]
    simpa only [map_mul,map_one,Prod.fst_mul,Prod.fst_one] using congrArg (fun z => (F z).1) w
  let a := F.symm (r,1)
  let a' := F.symm (r',1)
  have aa' : a*a' = 1 := by
    apply F.injective
    simp [a,a',rr']
  let unit : (ZMod (p*q))ˣ := ⟨a,a',aa',by rwa [mul_comm a' a]⟩
  have re : r^e = -1 := by
    simpa only [r,map_pow,map_neg,map_one,Prod.fst_neg,Prod.fst_one] using
      congrArg (fun z => (F z).1) sign
  letI : Fact (2 < p) := ⟨hp⟩
  letI : Fact (2 < q) := ⟨hq⟩
  refine ⟨unit,?_⟩
  intro hum
  change a^e = 1 ∨ a^e = -1 at hum
  rcases hum with one|neg
  · have eq := congrArg (fun z => (F z).1) one
    exact ZMod.neg_one_ne_one (by simpa [a,re,map_pow] using eq)
  · have eq := congrArg (fun z => (F z).2) neg
    exact ZMod.neg_one_ne_one (by simpa [a,map_pow] using eq.symm)

theorem passing_coprime_product_half {p q : ℕ} (hp : 2 < p) (hq : 2 < q)
    (coprime : p.Coprime q) :
    2 * (passingBases (p*q)).card ≤ p*q-1 := by
  classical
  let n := p*q
  have hn : 1 < n := by
    have bound := Nat.mul_le_mul (show 3 ≤ p by omega) (show 3 ≤ q by omega)
    dsimp [n]; omega
  letI : NeZero n := ⟨by omega⟩
  let t := (splitTwos (n-1)).1
  let d := (splitTwos (n-1)).2
  have hd : d % 2 = 1 := splitTwos_odd (by omega)
  let E (j : ℕ) : Prop := ∃ u : (ZMod n)ˣ, (u : ZMod n)^(2^j*d) = -1
  let j := Nat.findGreatest E t
  have e0 : E 0 := by
    refine ⟨⟨-1,-1,by simp,by simp⟩,?_⟩
    change (-1 : ZMod n) ^ (2^0*d) = -1
    rw [pow_zero,one_mul,neg_one_pow_eq_pow_mod_two,hd,pow_one]
  obtain ⟨a,ha⟩ := Nat.findGreatest_spec (P := E) (Nat.zero_le t) e0
  have H := unit_mixed_sign hp hq coprime a ha
  obtain ⟨bad,hbad⟩ := H
  apply passing_into_subgroup hn (signSubgroup n (2^j*d)) bad hbad
  intro b hb u hue
  have pass : millerWitness n b = false := by simpa using (Finset.mem_filter.mp hb).2
  simp only [millerWitness,modPow_correct,ZMod.natCast_mod,Nat.cast_pow] at pass
  have shape := witnessChain_passes_shape t ((b : ZMod n)^d) pass
  have poweq (i : ℕ) : ((b : ZMod n)^d)^(2^i) = (b : ZMod n)^(2^i*d) := by
    rw [← pow_mul,mul_comm]
  change ((u : ZMod n)^(2^j*d) = 1 ∨ (u : ZMod n)^(2^j*d) = -1)
  rw [hue,← poweq]
  rcases shape with one|⟨i,hi,neg⟩
  · simp [one]
  · have ei : E i := ⟨u,by rw [hue,← poweq]; exact neg⟩
    have le : i ≤ j := Nat.le_findGreatest (P := E) hi.le ei
    obtain ⟨extra,hij⟩ := Nat.exists_eq_add_of_le le
    rw [hij,pow_add,pow_mul,neg]
    exact (neg_one_pow_eq_or (ZMod n) _).elim Or.inl Or.inr

/-- Theorem 31.38 for odd composite n. The square-divisor case uses the
explicit square-zero Fermat witness, and the coprime case uses mixed CRT signs. -/
theorem passing_composite_half {n : ℕ} [Fintype (ZMod n)ˣ]
    (hn : 1 < n) (odd : n%2 = 1) (np : ¬ n.Prime) :
    2 * (passingBases n).card ≤ n-1 := by
  classical
  let p := n.minFac
  let q := n / p
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have eq : p*q = n := by exact Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have qg : 1 < q := by
    have qp : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)) prime.pos
    by_contra h
    have e : q = 1 := by omega
    rw [e,mul_one] at eq
    exact np (eq ▸ prime)
  by_cases cop : p.Coprime q
  · have p2 : 2 < p := by
      have e : p ≠ 2 := by
        intro e
        rw [e] at eq
        omega
      have := prime.two_le
      omega
    have q2 : 2 < q := by
      by_contra h
      have e : q = 2 := by omega
      rw [e,Nat.mul_comm] at eq
      omega
    simpa [eq] using passing_coprime_product_half p2 q2 cop
  · have d : p ∣ q := by
      by_contra hn
      exact cop ((prime.coprime_iff_not_dvd).mpr hn)
    obtain ⟨u,hu⟩ := square_divisor_fermat hn prime.one_lt (by rw [← eq]; exact Nat.mul_dvd_mul_left _ d)
    exact passing_non_carmichael_half hn u hu

/-- Mixed CRT signs give a nontrivial square root of one. -/
theorem mixed_square_root {p q : ℕ} (hp : 2 < p) (hq : 2 < q) (hc : p.Coprime q) :
    ∃ r : ZMod (p*q), r^2 = 1 ∧ r ≠ 1 ∧ r ≠ -1 := by
  let F := ZMod.chineseRemainder hc
  let r := F.symm (-1,1)
  letI : Fact (2 < p) := ⟨hp⟩
  letI : Fact (2 < q) := ⟨hq⟩
  refine ⟨r, F.injective (by simp [r,map_pow,pow_two]), ?_,?_⟩
  · intro eq
    exact ZMod.neg_one_ne_one (by simpa [r] using congrArg (fun z => (F z).1) eq)
  · intro eq
    exact ZMod.neg_one_ne_one (by simpa [r] using congrArg (fun z => (F z).2) eq.symm)

def witnesses (n : ℕ) : Finset ℕ := (Finset.Ico 1 n).filter (fun a => millerWitness n a = true)

theorem composite_witness_count {n : ℕ} [Fintype (ZMod n)ˣ]
    (hn : 1 < n) (odd : n%2 = 1) (np : ¬ n.Prime) :
    n-1 ≤ 2 * (witnesses n).card := by
  have bound := passing_composite_half hn odd np
  have partition := Finset.filter_card_add_filter_neg_card_eq_card
    (s:=Finset.Ico 1 n) (p:=fun a => millerWitness n a = true)
  have eq : (witnesses n).card + (passingBases n).card = n-1 := by
    simpa [witnesses,passingBases] using partition
  omega

/-- Counting independent s-tuples gives the textbook exponential bound
whenever the single-round bound has been proved. -/
theorem passing_tuple_half {n s : ℕ} (h : 2 * (passingBases n).card ≤ n-1) :
    2 ^ s * Fintype.card (Fin s → ↥(passingBases n)) ≤ (n-1) ^ s := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← mul_pow]
  exact Nat.pow_le_pow_left h s

/-- The Fermat condition on all units forces squarefreeness. -/
theorem fermat_units_no_square_divisor {n p : ℕ} (hn : 1 < n) (hp : 1 < p)
    (all : ∀ u : (ZMod n)ˣ, (u : ZMod n)^(n-1) = 1) : ¬ p*p ∣ n := by
  intro d
  obtain ⟨u,uBad⟩ := square_divisor_fermat hn hp d
  exact uBad (all u)

theorem fermat_prime_factor_degree {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (cop : p.Coprime q)
    (all : ∀ a : (ZMod (p*q))ˣ, (a : ZMod (p*q))^(p*q-1) = 1) :
    p-1 ∣ q-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let F := ZMod.chineseRemainder cop
  let a := F.symm ((g : ZMod p),1)
  let b := F.symm ((↑(g⁻¹) : ZMod p),1)
  have ab : a*b = 1 := by
    apply F.injective
    have eq : ((g : ZMod p) * (↑(g⁻¹) : ZMod p)) = 1 :=
      congrArg Units.val (mul_inv_cancel g)
    rw [map_mul,map_one]
    rw [show F a = ((g : ZMod p),1) from F.apply_symm_apply _,
      show F b = ((↑(g⁻¹) : ZMod p),1) from F.apply_symm_apply _]
    exact Prod.ext eq (mul_one _)
  let unit : (ZMod (p*q))ˣ := ⟨a,b,ab,by rwa [mul_comm b a]⟩
  have gp : g ^ (p*q-1) = 1 := by
    apply Units.ext
    have hu := all unit
    exact (by simpa [unit,a,map_pow] using congrArg (fun z => (F z).1) hu)
  have card : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  have dvd := orderOf_dvd_of_pow_eq_one gp
  rw [hg,card] at dvd
  have eq : p*q-1 = (p-1)*q+(q-1) := by
    rw [Nat.sub_mul,one_mul]
    have hmul := Nat.mul_le_mul_right q (show 1 ≤ p from hp.one_lt.le)
    simp only [one_mul] at hmul
    omega
  rw [eq] at dvd
  exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr dvd

/-- A product of two distinct primes cannot satisfy the Fermat condition on
all units. Together with the square-divisor lemma this excludes two prime factors. -/
theorem two_primes_fermat_fails {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    ∃ a : (ZMod (p*q))ˣ, (a : ZMod (p*q))^(p*q-1) ≠ 1 := by
  by_contra no
  push_neg at no
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have d1 := fermat_prime_factor_degree hp hq.pos cop no
  have swapped : ∀ a : (ZMod (q*p))ˣ, (a : ZMod (q*p))^(q*p-1) = 1 := by
    rw [Nat.mul_comm q p]
    exact no
  have d2 := fermat_prime_factor_degree hq hp.pos cop.symm swapped
  have eq := Nat.dvd_antisymm d1 d2
  have p2 := hp.two_le
  have q2 := hq.two_le
  omega

/-- A composite satisfying Fermat's congruence for every unit has
at least three distinct prime factors. -/
theorem fermat_composite_three_primes {n : ℕ} (hn : 1 < n) (np : ¬ n.Prime)
    (all : ∀ a : (ZMod n)ˣ, (a : ZMod n)^(n-1) = 1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p*q*r ∣ n := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have f1 : p*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 1 < m := by
    have pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)) hp.pos
    by_contra no
    have e : m = 1 := by omega
    rw [e,mul_one] at f1
    exact np (f1 ▸ hp)
  have nm : ¬ m.Prime := by
    intro prime
    by_cases pe : p = m
    · have d : p*p ∣ n := by rw [← f1,pe]
      exact fermat_units_no_square_divisor hn hp.one_lt all d
    · obtain ⟨u,h⟩ := two_primes_fermat_fails hp prime pe
      have all' : ∀ a : (ZMod (p*m))ˣ, (a : ZMod (p*m))^(p*m-1) = 1 := by
        rw [f1]
        exact all
      exact h (all' u)
  let q := m.minFac
  let k := m / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have f2 : q*k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hk : 1 < k := by
    have pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)) hq.pos
    by_contra no
    have e : k = 1 := by omega
    rw [e,mul_one] at f2
    exact nm (f2 ▸ hq)
  let r := k.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have dvd : p*q*r ∣ n := by
    rw [← f1,← f2,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (Nat.minFac_dvd k))
  have pq : p ≠ q := by
    intro eq
    have dd : p*p ∣ p*q*r := by rw [← eq]; exact dvd_mul_right _ _
    exact fermat_units_no_square_divisor hn hp.one_lt all (dd.trans dvd)
  have pr : p ≠ r := by
    intro eq
    have dd : p*p ∣ p*q*r := by rw [← eq,mul_right_comm]; exact dvd_mul_right _ _
    exact fermat_units_no_square_divisor hn hp.one_lt all (dd.trans dvd)
  have qr : q ≠ r := by
    intro eq
    have dd : q*q ∣ p*q*r := by rw [← eq,mul_assoc]; exact dvd_mul_left _ _
    exact fermat_units_no_square_divisor hn hq.one_lt all (dd.trans dvd)
  exact ⟨p,q,r,hp,hq,hr,pq,pr,qr,dvd⟩

/-- The LCM of the prime-power Euler exponents divides their product. -/
theorem lcm_exponents_dvd_product (xs : List ℕ) :
    (xs.foldr Nat.lcm 1) ∣ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,List.prod_cons]
    exact (Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul (dvd_refl x) ih)

end CLRS.NumberTheoryAlgorithms
