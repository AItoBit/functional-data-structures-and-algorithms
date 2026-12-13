import VEB.SpaceSparse
import Mathlib.Data.List.Nodup

namespace CLRS.VEB.Space.Sparse

open Cost (lower upper)

def clusterRecords (hs : List ℕ) : List (ℕ × Tree) :=
  hs.map fun h => (h, singleton 1)

theorem find_records {hs : List ℕ} {h : ℕ} (fresh : h ∉ hs) :
    find h (clusterRecords hs) = .vacant := by
  induction hs with
  | nil => rfl
  | cons j hs ih =>
    simp only [List.mem_cons,not_or] at fresh
    change (if h = j then singleton 1 else find h (clusterRecords hs)) = .vacant
    rw [if_neg fresh.1, ih fresh.2]

theorem set_records {hs : List ℕ} {h : ℕ} (fresh : h ∉ hs) :
    set h (singleton 1) (clusterRecords hs) = clusterRecords (hs++[h]) := by
  induction hs with
  | nil => rfl
  | cons j hs ih =>
    simp only [List.mem_cons,not_or] at fresh
    change (if h = j then (h,singleton 1)::clusterRecords hs else
      (j,singleton 1)::set h (singleton 1) (clusterRecords hs)) = (j,singleton 1)::clusterRecords (hs++[h])
    rw [if_neg fresh.1, ih fresh.2]

theorem records_nodes (hs : List ℕ) : childNodes (clusterRecords hs) = hs.length := by
  induction hs with
  | nil => simp [clusterRecords,childNodes]
  | cons j hs ih =>
    change childNodes ((j,singleton 1)::clusterRecords hs) = hs.length+1
    rw [childNodes,singleton_space,ih,Nat.add_comm]

def liftKey (bits h : ℕ) : ℕ := 2^bits*h+1

theorem liftKey_inj (bits : ℕ) : Function.Injective (liftKey bits) := by
  intro x y e
  have pos : 0 < 2 ^ bits := Nat.two_pow_pos _
  apply Nat.eq_of_mul_eq_mul_left pos
  unfold liftKey at e
  omega

theorem scale_gt_one {bits : ℕ} (hb : 0 < bits) : 1 < 2 ^ bits := by
  apply Nat.one_lt_pow
  · omega
  · omega

theorem lift_lt {bits h : ℕ} (hb : 0 < bits) (hh : h < 2^bits) :
    liftKey bits h < 2^(2*bits) := by
  have a := Nat.mul_le_mul_left (2^bits) (Nat.succ_le_of_lt hh)
  rw [Nat.mul_succ] at a
  rw [Nat.two_mul, pow_add]
  unfold liftKey
  have c := scale_gt_one hb
  omega

theorem insert_distinct_cluster (bits h M : ℕ) (s : Tree) (hs : List ℕ)
    (hb : 0 < bits) (fresh : h ∉ hs) :
    insert (2*bits) (liftKey bits h) (.node 0 M s (clusterRecords hs)) =
      .node 0 (max (liftKey bits h) M) (insert bits h s) (clusterRecords (hs++[h])) := by
  have lo : lower (2*bits) = bits := by unfold lower; omega
  have hi : upper (2*bits) = bits := by unfold upper; omega
  have p := scale_gt_one hb
  have hz : (2^bits*h+1) / 2^bits = h := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt p, Nat.add_zero]
  have low : (2^bits*h+1) % 2^bits = 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p]
  unfold insert
  rw [insertCount,dif_pos (by omega : 1 < 2*bits)]
  simp [lo,hi,liftKey,hz,low,find_records fresh,set_records fresh]

theorem load_lift (bits : ℕ) (hb : 0 < bits) (s : Tree) (M : ℕ) (a b : List ℕ)
    (distinct : (a ++ b).Nodup) :
    ∃ M', load (2*bits) (.node 0 M s (clusterRecords a)) (b.map (liftKey bits)) =
      .node 0 M' (load bits s b) (clusterRecords (a++b)) := by
  induction b generalizing s M a with
  | nil => exact ⟨M, by simp [load]⟩
  | cons h b ih =>
    have fresh : h ∉ a := by
      intro hm
      exact (List.nodup_append.mp distinct).2.2 hm (by simp)
    have d : ((a++[h])++b).Nodup := by simpa [List.append_assoc] using distinct
    obtain ⟨M', e⟩ := ih (insert bits h s) (max (liftKey bits h) M) (a++[h]) d
    refine ⟨M',?_⟩
    simp only [load,List.map_cons,List.foldl_cons,insert_distinct_cluster bits h M s a hb fresh]
    simpa [load,List.append_assoc] using e

def width : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * width n

theorem width_pos (n : ℕ) : 0 < width n := by
  induction n with
  | zero => decide
  | succ n ih => simp [width]; omega

def witnessKeys : ℕ → List ℕ
  | 0 => [0]
  | n+1 => 0 :: (witnessKeys n).map (liftKey (width n))

theorem witness_bound (n : ℕ) : ∀ x ∈ witnessKeys n, x < 2^width n := by
  induction n with
  | zero => simp [witnessKeys,width]
  | succ n ih =>
    intro x h
    simp only [witnessKeys,List.mem_cons] at h
    rcases h with rfl | hh
    · exact Nat.two_pow_pos _
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
      exact lift_lt (width_pos _) (ih _ hy)

theorem witness_nodup (n : ℕ) : (witnessKeys n).Nodup := by
  induction n with
  | zero => simp [witnessKeys]
  | succ n ih =>
    rw [witnessKeys,List.nodup_cons]
    refine ⟨?_,(List.nodup_map_iff (liftKey_inj _)).2 ih⟩
    intro h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    unfold liftKey at e
    omega

theorem witness_length (n : ℕ) : (witnessKeys n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [witnessKeys,ih]

theorem witness_load (n : ℕ) :
    ∃ M, load (width (n+1)) empty (witnessKeys (n+1)) =
      .node 0 M (load (width n) empty (witnessKeys n)) (clusterRecords (witnessKeys n)) := by
  obtain ⟨M,h⟩ := load_lift (width n) (width_pos n) empty 0 [] (witnessKeys n)
    (by simpa using witness_nodup n)
  refine ⟨M,?_⟩
  simp only [width,witnessKeys,load,List.foldl_cons]
  rw [show insert (2 * width n) 0 empty = .node 0 0 empty (clusterRecords []) by
    simp [insert,insertCount,empty,singleton,clusterRecords]]
  simpa [load] using h

/-- All keys are distinct and in range. The trace uses inserts only; for
n+1 keys its final tree allocates exactly (n+1)(n+2)/2 separate nodes. -/
theorem witness_nodes (n : ℕ) :
    2 * nodes (load (width n) empty (witnessKeys n)) = (n+1)*(n+2) := by
  induction n with
  | zero => simp [load,empty,witnessKeys,width,insert,insertCount,singleton_space]
  | succ n ih =>
    obtain ⟨_,h⟩ := witness_load n
    rw [h,nodes,records_nodes,witness_length]
    calc
      _ = 2 * nodes (load (width n) empty (witnessKeys n)) + (2*(n+2)) := by omega
      _ = _ := by
        rw [ih, ← Nat.add_mul]
        exact Nat.mul_comm (n+1+2) (n+2)

/-- The linear claim in Problem 20-1(f), with a constant uniform in
universe size, fails for the explicit separate node representation. -/
theorem no_uniform_linear_space :
    ¬ ∃ C : ℕ, ∀ n : ℕ, nodes (load (width n) empty (witnessKeys n)) ≤ C*(witnessKeys n).length := by
  rintro ⟨C,h⟩
  have hn := h (2*C+1)
  rw [witness_length] at hn
  have e := witness_nodes (2*C+1)
  have w := Nat.mul_le_mul_left 2 hn
  rw [e, ← Nat.mul_assoc] at w
  have c : 2*C < 2*C+1+2 := by omega
  have d := Nat.mul_lt_mul_of_pos_right c (by omega : 0 < 2*C+1+1)
  rw [Nat.mul_comm (2*C+1+2)] at d
  omega

end CLRS.VEB.Space.Sparse
