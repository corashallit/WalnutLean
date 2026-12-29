import WalnutLean.Machine

/-!
# Running a two-track machine directly on natural numbers

This gives a convenient induction principle for interpreting the *answer*
automaton to an open query. In particular, a mathematician can read off a
closed form from its graph and prove it independently of the generator.
-/

namespace WalnutLean

/-- One column of a two-track word, in track order. -/
def pairCol (a b : Bool) : Col 2 := pushBit (pushBit (blank 0) b) a

/-- Low bit of a natural number. -/
def low (n : Nat) := decide (n % 2 = 1)

theorem low_split (n : Nat) : 2 * (n / 2) + (low n).toNat = n := by
  unfold low
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

@[simp] theorem low_append (n : Nat) (b : Bool) : low (2*n + b.toNat) = b := by
  unfold low
  cases b <;> simp <;> omega

theorem pairCol_eta (c : Col 2) :
    pairCol (c.val.testBit 0) (c.val.testBit 1) = c := by
  have : ∀ d : Fin 4, pairCol (d.val.testBit 0) (d.val.testBit 1) = d := by decide
  apply this

namespace Machine

variable {Q : Type}

def pairState (A : Machine 2 Q) (x y : Nat) : Q :=
  if h : x = 0 ∧ y = 0 then A.start
  else A.step (A.pairState (x/2) (y/2)) (pairCol (low x) (low y))
termination_by x + y
decreasing_by omega

theorem pair_zero (A : Machine 2 Q) : A.pairState 0 0 = A.start := by
  rw [pairState, dif_pos (by simp)]

variable {A : Machine 2 Q}

theorem pair_append (pad : A.step A.start (blank _) = A.start)
    (x y : Nat) (a b : Bool) :
    A.pairState (2*x + a.toNat) (2*y + b.toNat) =
      A.step (A.pairState x y) (pairCol a b) := by
  by_cases h : 2*x + a.toNat = 0 ∧ 2*y + b.toNat = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : x = 0 ∧ y = 0 ∧ a = false ∧ b = false := by
      cases a <;> cases b <;> simp at * <;> omega
    rw [h.1, pair_zero]
    exact pad.symm
  rw [pairState, dif_neg h, low_append, low_append,
      show (2*x + a.toNat)/2 = x by cases a <;> simp <;> omega,
      show (2*y + b.toNat)/2 = y by cases b <;> simp <;> omega]

theorem run_eq_pair (pad : A.step A.start (blank _) = A.start) (w : Word 2) :
    A.run w = A.pairState (values w 0) (values w 1) := by
  induction w using snocInduction with
  | nil => simp [pair_zero]
  | snoc w c ih =>
    rw [run_snoc, ih, values_snoc, values_snoc]
    unfold digit
    rw [pair_append pad]
    exact congrArg (A.step _) (pairCol_eta c).symm

theorem Recognizes.pair_iff {P : Nat → Nat → Prop}
    (h : A.Recognizes (fun v => P (v 0) (v 1)))
    (pad : A.step A.start (blank _) = A.start) (x y : Nat) :
    A.accept (A.pairState x y) = true ↔ P x y := by
  obtain ⟨w, hw⟩ := exists_word (extend x (fun _ : Fin 1 => y))
  have he := h w
  rw [accepts, run_eq_pair pad, hw] at he
  exact he

end Machine
end WalnutLean
