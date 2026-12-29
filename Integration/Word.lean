import HankelEight.Auto8
import WalnutLean.Pair
import WalnutLean.Sequence

/-!
# Identifying a generated word with the sequence in the H8 paper

The finite condition below checks the initial state, 44 transitions and
22 outputs. The proof uses the supplement's correctness theorem once, for
an arbitrary natural index. The same bridge works across separate queries.
-/

namespace Integration

open Hankel.Auto8 WalnutLean

abbrev SameTable (M : Binary) : Prop :=
  M.start = 0 ∧
  (∀ q : Fin 22, ∀ b : Bool, M.step q.val b.toNat = (delta q b).val) ∧
  (∀ q : Fin 22, (M.output q.val : Int) = result q)

variable {M : Binary}

private theorem canonical (table : SameTable M) (pad : M.Padded) (n : Nat) :
    ∃ w : List Bool, w.foldl next 0 = n ∧ M.state n = (trace w).val := by
  by_cases h : n = 0
  · subst n
    refine ⟨[], rfl, ?_⟩
    rw [Binary.state_zero, table.1]
    rfl
  obtain ⟨w, hw, hs⟩ := canonical table pad (n/2)
  refine ⟨w ++ [low n], ?_, ?_⟩
  · rw [List.foldl_append, hw, List.foldl_cons, List.foldl_nil]
    have hh := low_split n
    cases ht : low n <;> rw [ht] at hh <;> simpa [next] using hh
  · have hs' := Binary.state_append pad (n/2) (low n).toNat
      (by cases low n <;> decide)
    rw [low_split, hs, table.2.1] at hs'
    rw [trace, List.foldl_append]
    exact hs'
termination_by n
decreasing_by omega

theorem word_eq (table : SameTable M) (pad : M.Padded) (n : Nat) :
    (M.get n : Int) = Hankel.a n := by
  obtain ⟨w, hw, hs⟩ := canonical table pad n
  rw [Binary.get, hs, table.2.2, table_correct, hw]

end Integration
