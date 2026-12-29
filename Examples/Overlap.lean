import Examples.OverlapData
import Examples.ThueMorse

/-!
# Thue–Morse is overlap-free

Walnut searches for a start `m` and a positive period `p` with matching
letters at offsets `i` and `p+i` for every `i` in the **closed** interval [0,p].

    (p>=1) & Ai i<=p => T[m+i]=T[m+p+i]

The generated theorem rules out every such pair. Here we identify Walnut's
two-state machine with the usual recursive sequence. This is the `tm_overlap` statement from
LeftToSolve's MO 452473 example, written with core Lean's `Nat`.
-/

namespace Examples.Overlap

open ThueMorse OverlapData

/-- Every factor of length 2p+1 has a mismatch at distance p, for p > 0. -/
theorem tm_overlap (p : Nat) (hp : 0 < p) (m : Nat) :
    ¬ ∀ i : Nat, i ≤ p → thueMorse (m + i) = thueMorse (m + p + i) := by
  intro h
  exact OverlapData.query m p
    ⟨hp, fun i hi => (same_letter (M := wordT) (by decide +kernel) _ _).mpr (h i hi)⟩

end Examples.Overlap
