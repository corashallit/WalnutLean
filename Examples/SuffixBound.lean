import Examples.TwoDistances
import WalnutLean.Symbolic

/-!
# A suffix certificate of r+3 nodes for the very same relation

Start with the two accepting ages. Subtract one at each step until the
pair is [0,1]. Each node needs only two source states, independent of r.
-/

namespace Examples.SuffixBound

open WalnutLean Examples.TwoDistances

def graph (r : Nat) : Machine.Suffix 1 where
  size := r+3
  label i := ([], [r+2-i, r+2-i+1])
  edge i _ := min (i+1) (r+2)

def path : Nat → List Bool
  | 0 => [true]
  | i+1 => path i ++ [false]

def paths (r : Nat) := [] :: (List.range (r+1)).map path

theorem step (r q : Nat) (a : Col 1) (b : Bool) :
    (source r).step q (pushBit a b) = next r q (digit a 0) b.toNat := by
  change next r q (digit (pushBit a b) (0 : Fin 1).succ) (digit (pushBit a b) 0) = _
  rw [digit_succ, drop_push, digit_push_zero]

theorem reach (r i : Nat) (hi : i ≤ r+1) :
    (source r).run (Machine.hidden 1 (path i)) = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : Machine.hidden 1 (path (i+1)) =
        Machine.hidden 1 (path i) ++ [pushBit (blank 1) false] := by simp [path, Machine.hidden]
    rw [e, Machine.run_snoc, ih (by omega), step, next, if_neg (by omega),
        if_pos (by simp; omega)]

private theorem support (r i : Nat) (hi : i < r+3) :
    ∃ p ∈ paths r, (source r).run (Machine.hidden 1 p) ∈ ((graph r).label i).2 := by
  by_cases last : i = r+2
  · refine ⟨[], List.mem_cons.mpr (.inl rfl), ?_⟩
    change 0 ∈ [r+2-i, r+2-i+1]
    simp [last]
  · have h : r-i ≤ r+1 := by omega
    refine ⟨path (r-i), List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨r-i, List.mem_range.mpr (by omega), rfl⟩)), ?_⟩
    rw [reach r _ h]
    simp only [graph, List.mem_cons, List.not_mem_nil]
    omega

private theorem predecessor (r i : Nat) (hi : i < r+3) (a : Col 1) (q : Nat)
    (hq : q ∈ ((graph r).label ((graph r).edge i a)).2) :
    ∃ b, (source r).step q (pushBit a b) ∈ ((graph r).label i).2 := by
  simp only [graph, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [graph, step, List.mem_cons, List.not_mem_nil, or_false]
  have small : phase q (digit a 0) < 2 := by unfold phase; split <;> omega
  by_cases low : q < 2
  · by_cases last : i = r+2
    · refine ⟨false, ?_⟩
      rw [next, if_pos low, if_pos (by decide)]
      omega
    · by_cases h : phase q (digit a 0) = 0
      · refine ⟨true, ?_⟩
        rw [next, if_pos low, if_neg (by decide), if_pos h]
        omega
      · have z : q = 0 := by unfold phase at h; split at h <;> omega
        refine ⟨false, ?_⟩
        rw [next, if_pos low, if_pos (by decide)]
        omega
  · refine ⟨false, ?_⟩
    rw [next, if_neg low, if_pos ⟨rfl, by omega⟩]
    omega

/-- This is the executable condition used in the generated Lean files. -/
theorem upper (r : Nat) :
    (source r).suffix (constant 1 true) (graph r) (paths r) = true := by
  apply Machine.suffix_intro
  · change 0 < r+3
    omega
  · simp [graph]
  · simp [graph, source]
  · exact fun i hi => .inr (support r i hi)
  · intro i hi a
    refine ⟨?_, ?_, predecessor r i hi a⟩
    · change min (i+1) (r+2) < r+3
      omega
    · simp [graph]

end Examples.SuffixBound
