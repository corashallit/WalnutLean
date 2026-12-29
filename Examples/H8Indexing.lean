import Examples.Hankel
import Examples.Paperfold

/-!
# A positional theorem uses the choice of origin

Apply the two paperfolding conventions to the description of extremal
repetitions in H8. The statement about H8 itself stays unchanged.
-/

namespace Examples.H8Indexing

open WalnutLean Locations PaperfoldData Hankel

theorem bit (n : Nat) : wordP.get n = (!fold n).toNat := by
  have split : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases split with a | a
  · rw [a, Paperfold.even, fold_even, Bool.not_not]
    unfold low
    rcases (show (n/2)%2 = 0 ∨ (n/2)%2 = 1 by omega) with h | h <;>
      simp [h]
  · rw [a, Paperfold.odd, fold_odd]
    exact bit (n/2)
termination_by n
decreasing_by omega

private theorem equal (i j : Nat) : wordP.get i = wordP.get j ↔ fold i = fold j := by
  rw [bit, bit]
  cases fold i <;> cases fold j <;> decide

theorem using_library (i p : Nat) (hp : 6 ≤ p) :
    Period i (2*p-4) p ↔
    ∃ k r, wordP.get k = wordP.get (k+1) ∧ p = 2^(r+3) ∧ i = k*p + p/2 - 2 := by
  simp only [equal, locations i p hp]

theorem using_archive (i p : Nat) (hp : 6 ≤ p) :
    Period i (2*p-4) p ↔
    ∃ k r, wordOld.get (k+1) = wordOld.get (k+1+1) ∧ p = 2^(r+3) ∧ i = k*p + p/2 - 2 := by
  simp only [Paperfold.align, using_library i p hp]

/-- At k = 1, p = 8 the unshifted comparison predicts a spurious start. -/
theorem wrong_start :
    wordOld.get 1 = wordOld.get 2 ∧ ¬ Period 10 12 8 := by
  constructor
  · decide +kernel
  · intro h
    obtain ⟨k, _, e, _, hi⟩ := (using_library 10 8 (by decide)).mp h
    have : k = 1 := by omega
    subst k
    exact (by decide +kernel : wordP.get 1 ≠ wordP.get 2) e

end Examples.H8Indexing
