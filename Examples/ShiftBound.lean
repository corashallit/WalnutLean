import Examples.SuffixMinimum
import Examples.ShiftUse

/-! The counting lower bound applies to the actual Walnut table. -/

namespace Examples.ShiftBound

open WalnutLean Examples.PrefixBound Examples.ThueMorse Examples.Shift26

theorem table_correct : Correct 26 m10 := by
  intro w
  rw [m10_spec w]
  simp only [exists_eq_left, ← Logic.disj, ne_eq, same_letter (M := wordT) (by decide +kernel)]
  change ((_ ∨ _) ∧ _) ↔ Witness _ _ _
  constructor
  · rintro ⟨h | h, d⟩
    · exact .inl ⟨h, by rw [h] at d; exact d⟩
    · exact .inr ⟨h, by rw [h] at d; exact d⟩
  · rintro (⟨h, d⟩ | ⟨h, d⟩)
    · exact ⟨.inl h, by rw [h]; exact d⟩
    · exact ⟨.inr h, by rw [h]; exact d⟩

theorem prefix_minimum {g : Machine.Lower 1} {paths : List (List Bool)}
    (ok : m10.backward m11 g paths = true) : 3329 ≤ g.size :=
  at26 table_correct ok

theorem suffix_minimum {g : Machine.Suffix 1} {paths : List (List Bool)}
    (ok : m10.suffix m11 g paths = true) : 29 ≤ g.size :=
  Examples.SuffixMinimum.lower table_correct ok

end Examples.ShiftBound
