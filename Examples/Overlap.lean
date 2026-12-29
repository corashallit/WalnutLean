import Examples.OverlapData

/-!
# Thue–Morse is overlap-free

Walnut searches for a start `i` and a positive period `p` with no mismatch
between `x` and `x+p` anywhere in the **closed** interval [i,i+p].

    (p>=1) & ~Ex (T[x]!=T[x+p] & i<=x & x<=i+p)

The generated theorem rules out every such pair. Here we identify Walnut's
two-state machine with the usual recursive sequence and change coordinates
to the offset within the factor. This is the `tm_overlap` statement from
LeftToSolve's MO 452473 example, written with core Lean's `Nat`.
-/

namespace Examples.Overlap

open WalnutLean OverlapData

/-- False on zero. Appending a one flips the parity of the digit sum. -/
def thueMorse : Nat → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorse ((n + 1) / 2)
    else !thueMorse ((n + 1) / 2)

private theorem state_eq (n : Nat) : wordT.state n = (thueMorse n).toNat := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [Binary.state_zero, thueMorse]; rfl
    | succ n =>
      rw [Binary.state, dif_neg (by omega), thueMorse, ih ((n+1)/2) (by omega)]
      rcases (show (n+1)%2 = 0 ∨ (n+1)%2 = 1 by omega) with h | h <;>
        rw [h] <;> cases thueMorse ((n+1)/2) <;> rfl

theorem get_eq (n : Nat) : wordT.get n = (thueMorse n).toNat := by
  rw [Binary.get, state_eq]
  cases thueMorse n <;> rfl

/-- Every factor of length 2p+1 has a mismatch at distance p, for p > 0. -/
theorem tm_overlap (p : Nat) (hp : 0 < p) (m : Nat) :
    ¬ ∀ i : Nat, i ≤ p → thueMorse (m + i) = thueMorse (m + p + i) := by
  intro h
  apply OverlapData.result m p
  refine ⟨hp, ?_⟩
  rintro ⟨x, ⟨⟨y, hy, hne⟩, hmx⟩, hxp⟩
  apply hne
  have he := h (x - m) (by omega)
  rw [show m + (x - m) = x by omega, show m + p + (x - m) = y by omega] at he
  rw [get_eq, get_eq, he]

end Examples.Overlap
