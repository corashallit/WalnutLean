import WalnutLean.Sequence

/-!
# Thue–Morse

A reusable interface between the usual recursive definition and a binary
machine that stores the parity of the number of ones. Both word examples use
the same proof, independently of the generated module names.
-/

namespace Examples.ThueMorse

open WalnutLean

def thueMorse : Nat → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorse ((n + 1) / 2)
    else !thueMorse ((n + 1) / 2)

/-- This finite check fixes both the sequence and its output convention. -/
abbrev IsParity (M : Binary) : Prop :=
  M.start = 0 ∧
  (∀ x b : Bool, M.step x.toNat b.toNat = (x != b).toNat) ∧
  (∀ x : Bool, M.output x.toNat = x.toNat)

variable {M : Binary}

private theorem state_eq (h : IsParity M) (n : Nat) :
    M.state n = (thueMorse n).toNat := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [Binary.state_zero, thueMorse, h.1]; rfl
    | succ n =>
      rw [Binary.state, dif_neg (by omega), thueMorse, ih ((n+1)/2) (by omega)]
      rcases (show (n+1)%2 = 0 ∨ (n+1)%2 = 1 by omega) with h' | h' <;>
        rw [h'] <;> cases thueMorse ((n+1)/2)
      · exact h.2.1 false false
      · exact h.2.1 true false
      · exact h.2.1 false true
      · exact h.2.1 true true

theorem same_letter (h : IsParity M) (i j : Nat) :
    M.get i = M.get j ↔ thueMorse i = thueMorse j := by
  rw [Binary.get, Binary.get, state_eq h, state_eq h, h.2.2, h.2.2]
  cases thueMorse i <;> cases thueMorse j <;> decide

end Examples.ThueMorse
