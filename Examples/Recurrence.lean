import Examples.RecurrenceData
import Examples.ThueMorse

/-!
# Uniform recurrence with a linear bound

    Es ((k<=s & s<=k+9*l) & ~Ei (T[x+i]!=T[s+i] & i<l))

Every length-l factor occurs with a start in [k,k+9l]. This also covers
the empty factor. We translate the absolute start s to the shift j=s-k
in the statement of LeftToSolve's `tm_occurrence` lemma (MO 452473).
-/

namespace Examples.Recurrence

open ThueMorse RecurrenceData

theorem linear_bound (x len k : Nat) :
    ∃ j, j ≤ 9*len ∧ ∀ i : Fin len, thueMorse (k+j+i.val) = thueMorse (x+i.val) := by
  obtain ⟨s, ⟨hs, hb⟩, hmatch⟩ := RecurrenceData.result k len x
  refine ⟨s-k, by omega, ?_⟩
  intro i
  rw [show k + (s-k) = s by omega, ← same_letter (M := wordT) (by decide +kernel)]
  exact Eq.symm (Classical.byContradiction fun ne =>
    hmatch ⟨i.val, ⟨_, rfl, _, rfl, ne⟩, i.isLt⟩)

theorem tm_occurrence (k₀ len : Nat) :
    ∃ B : Nat, ∀ k : Nat, ∃ j : Nat, j < B ∧
      ∀ i : Fin len, thueMorse (k + j + i.val) = thueMorse (k₀ + i.val) :=
  ⟨9*len+1, fun k => by simpa only [Nat.lt_succ_iff] using linear_bound k₀ len k⟩

end Examples.Recurrence
