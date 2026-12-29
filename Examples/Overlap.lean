import Examples.OverlapData
import Examples.ThueMorse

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

open ThueMorse OverlapData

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
  exact (same_letter (M := wordT) (by decide +kernel) _ _).mpr he

end Examples.Overlap
