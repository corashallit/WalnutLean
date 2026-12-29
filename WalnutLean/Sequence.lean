import WalnutLean.Machine

/-!
# Automatic sequences

A sequence is interpreted at a natural index via its canonical binary expansion.
The zero-loop hypothesis connects this to the padded words read by acceptors.
-/

namespace WalnutLean

structure Binary where
  start : Nat
  step : Nat → Nat → Nat
  output : Nat → Nat

namespace Binary

def state (M : Binary) (i : Nat) : Nat :=
  if h : i = 0 then M.start else M.step (state M (i / 2)) (i % 2)
termination_by i
decreasing_by omega

def get (M : Binary) (i : Nat) := M.output (M.state i)

@[simp] theorem state_zero (M : Binary) : M.state 0 = M.start := by rw [state]; rfl

def Padded (M : Binary) : Prop := M.step M.start 0 = M.start

theorem state_append {M : Binary} (h : M.Padded) (i b : Nat) (hb : b < 2) :
    M.state (2 * i + b) = M.step (M.state i) b := by
  by_cases h0 : 2 * i + b = 0
  · rw [show i = 0 by omega, show b = 0 by omega, Nat.mul_zero, Nat.add_zero, state_zero]
    exact h.symm
  rw [state, dif_neg h0, show (2*i+b) / 2 = i by omega, show (2*i+b) % 2 = b by omega]

variable {n : Nat}

/-- Run two copies on any two tracks and compare their outputs. -/
def compare (M : Binary) (i j : Fin n) (eq : Bool) : Machine n (Nat × Nat) where
  start := (M.start, M.start)
  step q a := (M.step q.1 (digit a i), M.step q.2 (digit a j))
  accept q := (M.output q.1 == M.output q.2) == eq

theorem compare_run {M : Binary} (h : M.Padded) (i j : Fin n) (eq : Bool) (w : Word n) :
    (M.compare i j eq).run w = (M.state (values w i), M.state (values w j)) := by
  induction w using snocInduction with
  | nil => simp [compare]
  | snoc u a ih =>
    rw [Machine.run_snoc, ih, values_snoc, values_snoc,
        state_append h _ _ (digit_lt a i), state_append h _ _ (digit_lt a j)]
    rfl

theorem compare_eq {M : Binary} (h : M.Padded) (i j : Fin n) :
    (M.compare i j true).Recognizes (fun v => M.get (v i) = M.get (v j)) := by
  intro w
  rw [Machine.accepts, compare_run h]
  simp [compare, get]

theorem compare_ne {M : Binary} (h : M.Padded) (i j : Fin n) :
    (M.compare i j false).Recognizes (fun v => M.get (v i) ≠ M.get (v j)) := by
  intro w
  rw [Machine.accepts, compare_run h]
  simp [compare, get]

end Binary
end WalnutLean
