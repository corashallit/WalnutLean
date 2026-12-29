import WalnutLean.Sequence

/-! Single-track output tests such as T[x] = @0 in Walnut. -/

namespace WalnutLean.Binary

variable {n : Nat} {M : Binary}

def letter (M : Binary) (i : Fin n) (k : Nat) : Machine n Nat where
  start := M.start
  step q a := M.step q (digit a i)
  accept q := M.output q == k

theorem letter_run (h : M.Padded) (i : Fin n) (k : Nat) (w : Word n) :
    (M.letter i k).run w = M.state (values w i) := by
  induction w using snocInduction with
  | nil => simp [letter]
  | snoc u a ih =>
    rw [Machine.run_snoc, ih, values_snoc, state_append h _ _ (digit_lt a i)]
    rfl

theorem letter_eq (h : M.Padded) (i : Fin n) (k : Nat) :
    (M.letter i k).Recognizes (fun v => M.get (v i) = k) := by
  intro w
  rw [Machine.accepts, letter_run h]
  simp [letter, get]

end WalnutLean.Binary
