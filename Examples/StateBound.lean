import WalnutLean.Machine
import Examples.Direct

/-!
# How large must a deterministic intermediate be?

P r x means that letters at x and x + 2^r differ. After a prefix for x,
appending zeros exposes P r x, P (r-1) x, …, P 0 x. There are Fibonacci
many possible answer strings. Thus even a *minimal* machine for this
one-variable predicate can be large.
-/

namespace Examples.StateBound

open Examples.ThueMorse Examples.Direct WalnutLean

def P (r x : Nat) := thueMorse x ≠ thueMorse (x + 2^r)

theorem even_step (r x : Nat) : P (r+1) (2*x) ↔ P r x := by
  unfold P
  rw [Nat.pow_succ, show 2*x+2^r*2 = 2*(x+2^r) by omega, even, even]

theorem odd_step (r x : Nat) : P (r+1) (2*x+1) ↔ P r x := by
  unfold P
  rw [Nat.pow_succ, show 2*x+1+2^r*2 = 2*(x+2^r)+1 by omega, odd, odd]
  simp

theorem yes (x : Nat) : P 0 (2*x) := by
  unfold P
  rw [Nat.pow_zero, even, odd]
  cases thueMorse x <;> decide

theorem no (x : Nat) : ¬ P 0 (4*x+1) := by
  unfold P
  rw [Nat.pow_zero, show 4*x+1 = 2*(2*x)+1 by omega,
    show 2*(2*x)+1+1 = 2*(2*x+1) by omega, even (2*x+1), odd, even, odd]
  exact fun h => h rfl

private theorem parity (n : Nat) : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega

theorem odd_zero (n : Nat) : P 0 (2*n+1) ↔ ¬ P 0 n := by
  unfold P
  rw [Nat.pow_zero, show 2*n+1+1 = 2*(n+1) by omega, odd, even]
  cases thueMorse n <;> cases thueMorse (n+1) <;> decide

theorem half (k x : Nat) : P (k+1) x ↔ P k (x/2) := by
  rcases parity x with e | e
  · exact (congrArg (P (k+1)) e).to_iff.trans (even_step _ _)
  · exact (congrArg (P (k+1)) e).to_iff.trans (odd_step _ _)

theorem after_no (x : Nat) (h : ¬ P 0 x) : P 1 x := by
  rw [half]
  rcases parity x with e | e
  · exact (h (e.symm ▸ yes (x/2))).elim
  · apply Classical.byContradiction
    intro hn
    exact h ((congrArg (P 0) e).to_iff.mpr ((odd_zero _).mpr hn))

private def counts : Nat → Nat × Nat
  | 0 => (1, 2)
  | n+1 => let t := counts n; (t.2, t.2 + t.1)

/-- F(n+2), with F(0) = 0 and F(1) = 1. -/
def count (n : Nat) := (counts n).1

theorem recurrence (n : Nat) : count (n+2) = count (n+1) + count n := rfl

/-- Representatives for histories of length n, newest observation first.
    The two branches prepend a yes, or a no followed by a yes. -/
def representative : Nat → Nat → Nat
  | 0, _ => 0
  | 1, i => i
  | n+2, i =>
    if i < count (n+1) then 2 * representative (n+1) i
    else 4 * representative n (i - count (n+1)) + 1

theorem two_steps (k x : Nat) : P (k+2) (4*x+1) ↔ P k x := by
  rw [show 4*x+1 = 2*(2*x)+1 by omega, odd_step, even_step]

theorem separate (n i j : Nat) (hi : i < count n) (hj : j < count n)
    (agree : ∀ k, k < n → (P k (representative n i) ↔ P k (representative n j))) :
    i = j := by
  match n with
  | 0 =>
    change i < 1 at hi
    change j < 1 at hj
    omega
  | 1 =>
    change i < 2 at hi
    change j < 2 at hj
    have e := agree 0 (by decide)
    have h0 : P 0 (representative 1 0) := yes 0
    have h1 : ¬ P 0 (representative 1 1) := no 0
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · exact (h1 (e.mp h0)).elim
    · exact (h1 (e.mpr h0)).elim
    · rfl
  | n+2 =>
    rw [recurrence] at hi hj
    by_cases h : i < count (n+1) <;> by_cases g : j < count (n+1) <;>
      simp only [representative, h, g, if_true, if_false] at agree
    · exact separate (n+1) i j h g fun k hk => by
        simpa only [even_step] using agree (k+1) (by omega)
    · exact (no _ ((agree 0 (by omega)).mp (yes _))).elim
    · exact (no _ ((agree 0 (by omega)).mpr (yes _))).elim
    · have e := separate n (i-count (n+1)) (j-count (n+1)) (by omega) (by omega)
        (fun k hk => by simpa only [two_steps] using agree (k+2) (by omega))
      omega
termination_by n

def zeros (w : Word 1) : Nat → Word 1
  | 0 => w
  | k+1 => zeros w k ++ [blank 1]

theorem observe (w : Word 1) (r k : Nat) :
    P (r+k) (values (zeros w k) 0) ↔ P r (values w 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [zeros, values_snoc, digit_blank, Nat.add_zero, ← Nat.add_assoc, even_step, ih]

variable {Q : Type} {A : Machine 1 Q}

private theorem same_run {u v : Word 1} (e : A.run u = A.run v) (k : Nat) :
    A.run (zeros u k) = A.run (zeros v k) := by
  induction k with
  | zero => exact e
  | succ k ih => rw [zeros, zeros, Machine.run_snoc, Machine.run_snoc, ih]

/-- Every deterministic recognizer, regardless of representation, reaches
    at least F(r+3) distinct states. No minimality algorithm is assumed. -/
theorem lower_bound (r : Nat) (h : A.Recognizes (fun v => P r (v 0))) :
    ∃ f : Fin (count (r+1)) → Q, (∀ i j, f i = f j → i = j) ∧
      ∀ i, ∃ w, A.run w = f i := by
  let name (i : Fin (count (r+1))) : Env 1 := fun _ => representative (r+1) i.val
  let word (i) := Classical.choose (exists_word (name i))
  have rep (i) : values (word i) = name i := Classical.choose_spec (exists_word (name i))
  refine ⟨fun i => A.run (word i), ?_, fun i => ⟨word i, rfl⟩⟩
  intro i j e
  apply Fin.ext
  apply separate (r+1) i.val j.val i.isLt j.isLt
  intro k hk
  have eq : A.accepts (zeros (word i) (r-k)) ↔ A.accepts (zeros (word j) (r-k)) := by
    rw [Machine.accepts, Machine.accepts, same_run (A := A) (u := word i) (v := word j) e]
  rw [h, h] at eq
  have aux (w : Word 1) : P r (values (zeros w (r-k)) 0) ↔ P k (values w 0) := by
    have e' := observe w k (r-k)
    rwa [show k+(r-k) = r by omega] at e'
  simp only [aux, rep] at eq
  exact eq

theorem million (h : A.Recognizes (fun v => P 28 (v 0))) :
    ∃ f : Fin 1346269 → Q, (∀ i j, f i = f j → i = j) ∧
      ∀ i, ∃ w, A.run w = f i := by
  have bound := lower_bound 28 h
  rwa [show count (28+1) = 1346269 by decide +kernel] at bound

end Examples.StateBound
