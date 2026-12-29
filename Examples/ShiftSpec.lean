import Examples.ThueMorse
import Examples.Separation

/-!
# Apply the lower bounds to a concrete certificate from Walnut

The normal form below is precisely the formula checked before the last
projection. The exponent, parity machine and source table are parameters.
-/

namespace Examples.ShiftSpec

open WalnutLean Examples.ThueMorse Examples.PrefixBound Examples.Separation

theorem normalized (r : Nat) {A : Machine 2 Nat} {T : Binary} (hp : IsParity T)
    (spec : A.Recognizes (fun v =>
      (¬ (¬ (v 0 = 2^r) ∧ ¬ (v 0 = 2^(r+1)))) ∧
        ∃ z, z = v 1 + v 0 ∧ T.get (v 1) ≠ T.get z)) :
    Correct r A := by
  intro w
  rw [spec w]
  simp only [exists_eq_left, ← Logic.disj, ne_eq, same_letter hp]
  change ((_ ∨ _) ∧ _) ↔ Witness _ _ _
  constructor
  · rintro ⟨h | h, d⟩
    · exact .inl ⟨h, by rw [h] at d; exact d⟩
    · exact .inr ⟨h, by rw [h] at d; exact d⟩
  · rintro (⟨h, d⟩ | ⟨h, d⟩)
    · exact ⟨.inl h, by rw [h]; exact d⟩
    · exact ⟨.inr h, by rw [h]; exact d⟩

theorem prefix_optimal {r : Nat} {A : Machine 2 Nat} {g : Machine.Lower 1} {ps : List (List Bool)}
    (ha : Correct r A) (ok : A.backward (constant 1 true) g ps = true)
    (size : g.size = Histories.M (r+3)) : Minimum (PrefixSize A) g.size := by
  refine ⟨⟨g, ps, rfl, ok⟩, ?_⟩
  rintro _ ⟨h, p, rfl, e⟩
  rw [size]
  exact PrefixBound.lower ha e

theorem suffix_optimal {r : Nat} {A : Machine 2 Nat} {g : Machine.Suffix 1} {ps : List (List Bool)}
    (ha : Correct r A) (ok : A.suffix (constant 1 true) g ps = true)
    (size : g.size = r+3) : Minimum (SuffixSize A) g.size := by
  refine ⟨⟨g, ps, rfl, ok⟩, ?_⟩
  rintro _ ⟨h, p, rfl, e⟩
  rw [size]
  exact SuffixMinimum.lower ha e

end Examples.ShiftSpec
