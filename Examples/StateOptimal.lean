import Examples.StateBound

/-!
# The Fibonacci bound is attained

A state records the answers for the last r+1 prefixes. There are no
consecutive negative answers. Rank each history by the recursion used for
the lower bound. This gives an executable machine indexed by Fin (count (r+1))
without ever constructing a transition table with that many rows.
-/

namespace Examples.StateBound

open Examples.ThueMorse Examples.Direct WalnutLean

private theorem parity (n : Nat) : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega

private theorem odd_zero (n : Nat) : P 0 (2*n+1) ↔ ¬ P 0 n := by
  unfold P
  rw [Nat.pow_zero, show 2*n+1+1 = 2*(n+1) by omega, odd, even]
  cases thueMorse n <;> cases thueMorse (n+1) <;> decide

private theorem half (k x : Nat) : P (k+1) x ↔ P k (x/2) := by
  rcases parity x with e | e
  · exact (congrArg (P (k+1)) e).to_iff.trans (even_step _ _)
  · exact (congrArg (P (k+1)) e).to_iff.trans (odd_step _ _)

private theorem after_no (x : Nat) (h : ¬ P 0 x) : P 1 x := by
  rw [half]
  rcases parity x with e | e
  · exact (h (e.symm ▸ yes (x/2))).elim
  · apply Classical.byContradiction
    intro hn
    exact h ((congrArg (P 0) e).to_iff.mpr ((odd_zero _).mpr hn))

private instance (k x : Nat) : Decidable (P k x) := by unfold P; infer_instance

/-- Compute an index in the list of representatives. -/
def rank : (n : Nat) → Nat → Fin (count n)
  | 0, _ => ⟨0, by decide⟩
  | 1, x => if P 0 x then ⟨0, by decide⟩ else ⟨1, by decide⟩
  | n+2, x =>
    if P 0 x then
      let i := rank (n+1) (x/2)
      ⟨i.val, by rw [recurrence]; exact Nat.lt_add_right _ i.isLt⟩
    else
      let i := rank n (x/2/2)
      ⟨count (n+1) + i.val, by rw [recurrence]; exact Nat.add_lt_add_left i.isLt _⟩

def decode (n : Nat) (i : Fin (count n)) := representative n i.val

private theorem ranked (n x k : Nat) (hk : k < n) :
    P k x ↔ P k (decode n (rank n x)) := by
  match n with
  | 0 => omega
  | 1 =>
    have e : k = 0 := by omega
    subst k
    by_cases h : P 0 x
    · rw [rank, if_pos h]
      exact iff_of_true h (yes 0)
    · rw [rank, if_neg h]
      exact iff_of_false h (no 0)
  | n+2 =>
    by_cases h : P 0 x
    · have eq : decode (n+2) (rank (n+2) x) = 2 * decode (n+1) (rank (n+1) (x/2)) := by
        rw [rank, if_pos h, decode, representative, if_pos (rank (n+1) (x/2)).isLt]
        rfl
      rw [eq]
      cases k with
      | zero => exact iff_of_true h (yes _)
      | succ k =>
        rw [half k x, even_step]
        exact ranked (n+1) (x/2) k (by omega)
    · have eq : decode (n+2) (rank (n+2) x) = 4 * decode n (rank n (x/2/2)) + 1 := by
        simp only [decode, rank, if_neg h, representative, Nat.not_lt.mpr (Nat.le_add_right _ _),
          if_false, Nat.add_sub_cancel_left]
      rw [eq]
      match k with
      | 0 => exact iff_of_false h (no _)
      | 1 => exact iff_of_true (after_no x h) (after_no _ (no _))
      | k+2 =>
        rw [half (k+1) x, half k (x/2), show 4 * decode n (rank n (x/2/2)) + 1 =
          2 * (2 * decode n (rank n (x/2/2))) + 1 by omega, odd_step, even_step]
        exact ranked n (x/2/2) k (by omega)
termination_by n

def optimal (r : Nat) : Machine 1 (Fin (count (r+1))) where
  start := rank (r+1) 0
  step i a := rank (r+1) (2*decode (r+1) i + digit a 0)
  accept i := decide (P r (decode (r+1) i))

private theorem update (r x y d : Nat) (hd : d < 2)
    (h : ∀ k, k < r+1 → (P k x ↔ P k y)) (k : Nat) (hk : k < r+1) :
    P k (2*x+d) ↔ P k (2*y+d) := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · cases k with
    | zero => exact iff_of_true (yes x) (yes y)
    | succ k => simp only [Nat.add_zero, even_step, h k (by omega)]
  · cases k with
    | zero => rw [odd_zero, odd_zero, h 0 (by omega)]
    | succ k => rw [odd_step, odd_step, h k (by omega)]

/-- A matching upper bound for every r. -/
theorem optimal_correct (r : Nat) : (optimal r).Recognizes (fun v => P r (v 0)) := by
  intro w
  have inv : ∀ k, k < r+1 →
      (P k (values w 0) ↔ P k (decode (r+1) ((optimal r).run w))) := by
    induction w using snocInduction with
    | nil => exact ranked (r+1) 0
    | snoc w a ih =>
      intro k hk
      rw [values_snoc, Machine.run_snoc]
      exact (update _ _ _ _ (digit_lt a 0) ih k hk).trans (ranked _ _ k hk)
  exact decide_eq_true_iff.trans (inv r (by omega)).symm

end Examples.StateBound
