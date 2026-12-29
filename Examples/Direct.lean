import Examples.ThueMorseDef

/-! Direct proof from the recursive definition in Lean's standard library. -/

namespace Examples.Direct

open Examples.ThueMorse

theorem even (x : Nat) : thueMorse (2*x) = thueMorse x := by
  cases x with
  | zero => rfl
  | succ x =>
    rw [show 2*(x+1) = (2*x+1)+1 by omega, thueMorse,
      if_pos (by omega), show (2*x+1+1)/2 = x+1 by omega]

theorem odd (x : Nat) : thueMorse (2*x+1) = !thueMorse x := by
  rw [thueMorse, if_neg (by omega), show (2*x+1)/2 = x by omega]

/-- No monochromatic three-term progression has step a power of two. -/
theorem shifts (r x : Nat) :
    thueMorse x ≠ thueMorse (x+2^r) ∨ thueMorse x ≠ thueMorse (x+2*2^r) := by
  induction r generalizing x with
  | zero =>
    obtain ⟨n, rfl | rfl⟩ : ∃ n, x = 2*n ∨ x = 2*n+1 := ⟨x/2, by omega⟩
    · left
      rw [Nat.pow_zero, even, odd]
      cases thueMorse n <;> decide
    · by_cases e : thueMorse (2*n+1) = thueMorse (2*n+1+1)
      · right
        rw [Nat.pow_zero, e, show 2*n+1+1 = 2*(n+1) by omega,
          show 2*n+1+2*1 = 2*(n+1)+1 by omega, even, odd]
        cases thueMorse (n+1) <;> decide
      · exact Or.inl e
  | succ r ih =>
    rw [Nat.pow_succ]
    obtain ⟨n, rfl | rfl⟩ : ∃ n, x = 2*n ∨ x = 2*n+1 := ⟨x/2, by omega⟩
    · rw [show 2*n+2^r*2 = 2*(n+2^r) by omega,
        show 2*n+2*(2^r*2) = 2*(n+2*2^r) by omega, even, even, even]
      exact ih n
    · rw [show 2*n+1+2^r*2 = 2*(n+2^r)+1 by omega,
        show 2*n+1+2*(2^r*2) = 2*(n+2*2^r)+1 by omega, odd, odd, odd]
      simpa using ih n

theorem shift26 (x : Nat) :
    ∃ y : Nat, (y = 67108864 ∨ y = 134217728) ∧ thueMorse x ≠ thueMorse (x+y) := by
  rcases shifts 26 x with h | h
  · exact ⟨_, .inl rfl, h⟩
  · exact ⟨_, .inr rfl, h⟩

end Examples.Direct
