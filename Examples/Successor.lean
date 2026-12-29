import Examples.SuccData
import Examples.FalseConvData

/-!
# A true sentence, a false sentence and a concrete counterexample

These are complete Walnut runs for `Ax Ey y=x+1` and `Ay Ex y=x+1`.
Zero is represented by the empty word. The machine for the inner predicate
`~Ex y=x+1` accepts it.
-/

namespace Examples.Successor

theorem successor (x : Nat) : ∃ y : Nat, y = x+1 :=
  Classical.byContradiction fun h => SuccData.result ⟨x, h⟩

theorem false_converse : ¬ ∀ y : Nat, ∃ x : Nat, y = x+1 :=
  fun h => FalseConvData.result (fun ⟨y, hy⟩ => hy (h y))

theorem zero_witness : ¬ ∃ x : Nat, 0 = x+1 :=
  (FalseConvData.m2_spec []).mp rfl

end Examples.Successor
