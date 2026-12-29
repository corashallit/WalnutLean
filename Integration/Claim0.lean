import Integration.Word
import Examples.Claim0

/-!
# The paper's first Walnut command, in the paper's Lean notation

The generated theorem is about a particular table. The lemma in
`Integration.Word` lets us read it as a statement about `Hankel.a`.
-/

namespace Integration

open Examples.Claim0

theorem claim0 :
    ¬ (∃ i n : Nat, n ≥ 1 ∧
      ∀ u : Nat, u ≥ i ∧ u < i+n → Hankel.a u = Hankel.a (u+n)) := by
  have h := word_eq (M := wordH8) (by decide +kernel) wordH8_padded
  simp only [← h, Int.ofNat_inj]
  exact query

#print axioms claim0

end Integration
