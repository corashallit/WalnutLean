import Examples.ThueMorse
import Examples.Shift26

namespace Examples.ShiftUse

open Examples.ThueMorse Examples.Shift26

theorem shift26 (x : Nat) :
    ∃ y : Nat, (y = 67108864 ∨ y = 134217728) ∧ thueMorse x ≠ thueMorse (x+y) := by
  obtain ⟨y, hy, h⟩ := query x
  exact ⟨y, hy, fun e => h ((same_letter (M := wordT) (by decide +kernel) _ _).mpr e)⟩

end Examples.ShiftUse
