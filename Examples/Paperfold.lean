import Examples.PaperfoldData

/-!
# Two conventions for the regular paperfolding word

The two files are both called P.txt. The table linked from the published
examples has one extra leading zero. A positional statement must use
the corresponding start, even when it only compares equal factors.
-/

namespace Examples.Paperfold

open WalnutLean PaperfoldData

theorem align (n : Nat) : wordOld.get (n + 1) = wordP.get n := by
  rcases query n with h | h <;> exact h.1.trans h.2.symm

def SameBlock (a : Binary) (i j n : Nat) : Prop :=
  ∀ k : Nat, k < n → a.get (i+k) = a.get (j+k)

/-- An old call to factoreq(0,2,1) changes truth value in the new convention. -/
theorem differs : SameBlock wordOld 0 2 1 ∧ ¬ SameBlock wordP 0 2 1 := by
  constructor
  · intro k hk
    have : k = 0 := by omega
    subst k
    decide +kernel
  · exact fun h => (by decide +kernel : wordP.get 0 ≠ wordP.get 2) (h 0 (by decide))

theorem transfer (i j n : Nat) :
    SameBlock wordOld (i+1) (j+1) n ↔ SameBlock wordP i j n := by
  unfold SameBlock
  simp only [Nat.add_right_comm i 1, Nat.add_right_comm j 1, align]

/-- The current machine stores the last input bit in the low state bit. -/
private theorem invariant (n : Nat) :
    wordP.state n < 4 ∧ wordP.state n % 2 = n % 2 := by
  have step : ∀ q : Fin 4, ∀ b : Fin 2,
      wordP.step q b < 4 ∧ wordP.step q b % 2 = b.val := by decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n = 0
    · subst n
      rw [Binary.state_zero]
      decide +kernel
    rw [Binary.state, dif_neg e]
    exact step ⟨_, (ih (n/2) (by omega)).1⟩ ⟨_, Nat.mod_lt n (by decide)⟩

theorem even (n : Nat) : wordP.get (2*n) = n % 2 := by
  have lookup : ∀ q : Fin 4, wordP.output (wordP.step q 0) = q.val % 2 := by decide +kernel
  unfold Binary.get
  rw [show 2*n = 2*n+0 by rfl, Binary.state_append wordP_padded _ _ (by decide)]
  exact (lookup ⟨_, (invariant n).1⟩).trans (invariant n).2

theorem odd (n : Nat) : wordP.get (2*n+1) = wordP.get n := by
  have lookup : ∀ q : Fin 4, wordP.output (wordP.step q 1) = wordP.output q := by decide +kernel
  unfold Binary.get
  rw [Binary.state_append wordP_padded _ _ (by decide)]
  exact lookup ⟨_, (invariant n).1⟩

/-- With 0 read as +1 and 1 as -1, identify both tables with any sequence
    given by the usual recurrences. Only the values from index -1 on are used. -/
theorem signed (u : Int → Int) (init : u (-1) = 1)
    (he : ∀ n : Nat, u (2*n) = (-1 : Int)^n)
    (ho : ∀ n : Nat, u (2*n+1) = u n) :
    (∀ n : Nat, u n = (-1 : Int)^(wordP.get n)) ∧
    (∀ n : Nat, u (n-1 : Int) = (-1 : Int)^(wordOld.get n)) := by
  have h (n : Nat) : u n = (-1 : Int)^(wordP.get n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have split : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
      rcases split with a | a
      · rw [a, even, show (↑(2*(n/2) : Nat) : Int) = 2*↑(n/2) by omega, he]
        have pow (x : Nat) : (-1 : Int)^x = (-1 : Int)^(x%2) := by
          calc
            _ = (-1 : Int)^(x%2 + 2*(x/2)) := by rw [Nat.mod_add_div]
            _ = _ := by
              rw [Int.pow_add, Int.pow_mul, show (-1 : Int)^2 = 1 by decide,
                Int.one_pow, Int.mul_one]
        exact pow _
      · rw [a, odd, show (↑(2*(n/2)+1 : Nat) : Int) = 2*↑(n/2)+1 by omega, ho]
        exact ih _ (by omega)
  refine ⟨h, ?_⟩
  rintro (_ | n)
  · change u (-1) = _
    rw [init]
    decide +kernel
  · rw [align, show (↑(n+1) - 1 : Int) = ↑n by omega]
    exact h n

end Examples.Paperfold
