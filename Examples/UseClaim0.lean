import Examples.Claim0

/-!
# Using the generated theorem

Specializing the square test to blocks of length one rules out identical
adjacent letters. The proof below needs only the public theorem `query`.
-/

namespace Examples.UseClaim0

open Examples.Claim0

theorem adjacent (i : Nat) : wordH8.get i ≠ wordH8.get (i+1) := by
  intro h
  apply query
  refine ⟨i, 1, by decide, ?_⟩
  intro u hu
  rwa [show u = i by omega]

end Examples.UseClaim0
