import Integration.Word
import Examples.Proposition6

/-! The three original Walnut calculations give Proposition 6 for the
sequence defined in the authors' Lean supplement. -/

namespace Integration

open Examples.Proposition6 Examples.Claim0

theorem proposition6 : Statement Hankel.a := by
  have h := word_eq (M := wordH8) (by decide +kernel) wordH8_padded
  unfold Statement Period
  simp only [← h, Int.ofNat_inj]
  exact checked

#print axioms proposition6

end Integration
