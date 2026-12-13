import Greedy.Huffman
import Mathlib.Data.Nat.Fib.Basic

namespace CLRS.Greedy.Huffman

def grow (t : Tree) : List ℕ → Tree
  | [] => t
  | a :: as => grow (.fork (.leaf a) t) as

def ChainReady (w : ℕ) : List ℕ → Prop
  | [] => True
  | a :: as => (∀ b ∈ as, w ≤ b ∧ a ≤ b) ∧ ChainReady (w+a) as

theorem grow_leaves (t : Tree) (ws : List ℕ) :
    (leaves (grow t ws)).Perm (leaves t ++ ws) := by
  induction ws generalizing t with
  | nil => simp [grow]
  | cons a as ih =>
    rw [grow]
    exact (ih (.fork (.leaf a) t)).trans (by simpa [leaves] using
      (List.perm_middle (a:=a) (l₁:=leaves t) (l₂:=as)).symm)

theorem contract_cheapest (v w : ℕ) (ws : List ℕ)
    (bounds : ∀ a ∈ ws, v ≤ a ∧ w ≤ a) (t : Tree)
    (h : (leaves t).Perm (v::w::ws)) :
    ∃ c, (outside c).Perm ws ∧ cost (plug c (.leaf (v+w))) + v+w ≤ cost t := by
  by_cases q : v ≤ w
  · obtain ⟨c,hc,cc⟩ := cheapest_siblings _ _ _ q (fun a ha => (bounds a ha).2) t h
    have hu := contract_cost c v w
    exact ⟨c,hc,by omega⟩
  · obtain ⟨c,hc,cc⟩ := cheapest_siblings _ _ _ (le_of_not_ge q) (fun a ha => (bounds a ha).1)
      t (h.trans (.swap ..))
    have hu := contract_cost c w v
    rw [Nat.add_comm w v] at hu
    exact ⟨c,hc,by omega⟩

theorem grow_bound (t : Tree) (ws : List ℕ) (ready : ChainReady (weight t) ws) :
    ∀ q : Tree, (leaves q).Perm (weight t::ws) → cost (grow t ws) ≤ cost t + cost q := by
  induction ws generalizing t with
  | nil => intro q h; simp [grow]
  | cons a as ih =>
    intro q h
    obtain ⟨c,p,le⟩ := contract_cheapest _ _ _ ready.1 _ h
    have bp := (plug_leaves c (.leaf (weight t+a))).trans (p.cons (weight t+a))
    have cc := ih (.fork (.leaf a) t) (by simpa [weight,Nat.add_comm] using ready.2)
      (plug c (.leaf (weight t+a))) (by simpa [leaves,weight,Nat.add_comm a (weight t)] using bp)
    simp only [grow,cost,weight,Nat.zero_add] at *
    omega

def fibWeights (n : ℕ) := (List.range' 1 n).map Nat.fib

def fibCode : ℕ → Tree
  | 0 => .leaf 0
  | n+1 => grow (.leaf 1) ((List.range' 2 n).map Nat.fib)

theorem fib_ready (i n : ℕ) :
    ChainReady (Nat.fib (i+2)-1) ((List.range' (i+1) n).map Nat.fib) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    change ChainReady (Nat.fib (i+2)-1) (Nat.fib (i+1) :: (List.range' (i+1+1) n).map Nat.fib)
    refine ⟨?_,?_⟩
    · intro w hw
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      obtain ⟨k,hk,hj'⟩ := List.mem_range'.mp hj
      have jge : i+2 ≤ j := by omega
      have le := Nat.fib_mono (show i+2 ≤ j by omega)
      exact ⟨(Nat.sub_le ..).trans le, Nat.fib_mono (by omega : i+1 ≤ j)⟩
    · have hpos : 0 < Nat.fib (i+2) := by
        have := Nat.fib_mono (show 1 ≤ i+2 by omega)
        simp at this; exact this
      have step : Nat.fib (i+2)-1 + Nat.fib (i+1) = Nat.fib (i+1+2)-1 := by
        have law : Nat.fib (i+1+2) = Nat.fib (i+1) + Nat.fib (i+1+1) := Nat.fib_add_two
        rw [law,show i+1+1 = i+2 by omega]
        omega
      rw [step]
      exact ih (i+1)

theorem fib_optimal (n : ℕ) :
    (leaves (fibCode (n+1))).Perm (fibWeights (n+1)) ∧
      ∀ t, (leaves t).Perm (fibWeights (n+1)) → cost (fibCode (n+1)) ≤ cost t := by
  refine ⟨?_,?_⟩
  · exact grow_leaves (.leaf 1) _
  · intro t ht
    have h := fib_ready 1 n
    change ChainReady 1 ((List.range' 2 n).map Nat.fib) at h
    simpa [fibCode,cost] using grow_bound (.leaf 1) _ h t ht

theorem fib_eight :
    cost (fibCode 8) = 132 ∧ (leaves (fibCode 8)) = [21,13,8,5,3,2,1,1] := by decide

end CLRS.Greedy.Huffman
