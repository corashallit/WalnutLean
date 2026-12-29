import WalnutLean.Sequence

/-!
# Reading a one-variable Walnut answer as a theorem about binary digits

The binary expansion of zero is empty. This allows zero summands to
stand for unused places. Drop k low bits to inspect a prefix.
-/

namespace Examples.DigitSums

open WalnutLean

def bits (n : Nat) : Word 1 :=
  if h : n = 0 then [] else bits (n/2) ++ [⟨n%2, Nat.mod_lt _ (by decide)⟩]
termination_by n
decreasing_by omega

theorem push (n b : Nat) (hb : b < 2) (hn : 2*n+b ≠ 0) :
    bits (2*n+b) = bits n ++ [⟨b, hb⟩] := by
  rw [bits, dif_neg hn, show (2*n+b)/2 = n by omega]
  congr 2
  exact Fin.ext (by simp; omega)

private theorem col_value (a : Col 1) : digit a 0 = a.val := by
  have : ∀ c : Col 1, digit c 0 = c.val := by decide
  exact this a

theorem value (n : Nat) : values (bits n) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; rw [bits]; simp
    rw [bits, dif_neg h, values_snoc, ih _ (by omega), col_value]
    simp
    omega

/-- Number of ones minus number of zeros, ignoring leading zeros. -/
def excess (n : Nat) : Int :=
  ((bits n).count 1 : Int) - ((bits n).count 0 : Int)

def delta (b : Nat) : Int := if b = 0 then -1 else 1

@[simp] theorem excess_zero : excess 0 = 0 := by decide +kernel

theorem excess_push (n b : Nat) (hb : b < 2) (hn : 2*n+b ≠ 0) :
    excess (2*n+b) = excess n + delta b := by
  unfold excess
  rw [push _ _ hb hn]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    simp [List.count_append, delta, show (⟨0, by decide⟩ : Col 1) = 0 from rfl,
      show (⟨1, by decide⟩ : Col 1) = 1 from rfl] <;> omega

/-- A state invariant may refer to the number represented so far. -/
theorem invariant (A : Binary) (P : Nat → Nat → Prop) (base : P 0 A.start)
    (step : ∀ n q b, b < 2 → 2*n+b ≠ 0 → P n q → P (2*n+b) (A.step q b)) (n : Nat) :
    P n (A.state n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; rw [Binary.state_zero]; exact base
    rw [Binary.state, dif_neg h]
    have t := step (n/2) _ (n%2) (by omega) (by omega) (ih _ (by omega))
    rwa [show 2*(n/2)+n%2 = n by omega] at t

/-- A lower bound for a signed digit count on every live state.
    The dead state can never lead to an accepting state. -/
theorem lower (A : Binary) (k dead : Nat) (p : Nat → Int) (sign least : Int)
    (base : A.start = 0 ∧ 0 < k ∧ p 0 = 0)
    (step : ∀ i : Fin k, ∀ b : Fin 2, i.val ≠ 0 ∨ b.val ≠ 0 →
      let j := A.step i b
      j < k ∧ j ≠ 0 ∧ (j ≠ dead → i.val ≠ dead ∧ p j ≤ p i + sign * delta b))
    (out : ∀ i : Fin k, A.output i = 1 →
      i.val ≠ dead ∧ (i.val ≠ 0 → least ≤ p i))
    {n : Nat} (yes : A.get n = 1) : n = 0 ∨ least ≤ sign * excess n := by
  let P (m q : Nat) := q < k ∧ (m ≠ 0 → q ≠ 0) ∧ (q ≠ dead → p q ≤ sign * excess m)
  have h : P n (A.state n) := by
    apply invariant
    · simp [P, base.1, base.2.1, base.2.2]
    · rintro m q b hb hm ⟨hq, hn, hx⟩
      have tr := step ⟨q, hq⟩ ⟨b, hb⟩ (by simp; omega)
      refine ⟨tr.1, fun _ => tr.2.1, fun hd => ?_⟩
      obtain ⟨live, t⟩ := tr.2.2 hd
      rw [excess_push _ _ hb hm, Int.mul_add]
      exact Int.le_trans t (Int.add_le_add_right (hx live) _)
  have t := out ⟨_, h.1⟩ yes
  by_cases hn : n = 0
  · exact .inl hn
  · exact .inr (Int.le_trans (t.2 (h.2.1 hn)) (h.2.2 t.1))

/-- A finite set of exceptions and one state absorbing all larger inputs.
    Checking through 2*k-1 suffices. -/
theorem except (A : Machine 1 Nat) (k sink : Nat) (bad : Nat → Prop)
    (pos : 0 < k) (tail : ∀ n, k ≤ n → ¬bad n)
    (fixed : A.accept sink = true ∧ ∀ a, A.step sink a = sink)
    (small : ∀ i : Fin k, A.accept (A.run (bits i)) = true ↔ ¬bad i)
    (last : ∀ i : Fin k, A.run (bits (k+i.val)) = sink) (n : Nat) :
    A.accepts (bits n) ↔ ¬bad n := by
  have stays (m : Nat) (hm : k ≤ m) : A.run (bits m) = sink := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases h : m < 2*k
      · have e := last ⟨m-k, by omega⟩
        simpa [Nat.add_sub_of_le hm] using e
      rw [bits, dif_neg (by omega), Machine.run_snoc, ih _ (by omega) (by omega), fixed.2]
  by_cases h : n < k
  · exact small ⟨n, h⟩
  · exact iff_of_true (by rw [Machine.accepts, stays _ (by omega), fixed.1]) (tail n (by omega))

end Examples.DigitSums
