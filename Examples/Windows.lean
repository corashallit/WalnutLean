import Examples.ThueMorse
import Examples.WindowsData

/-!
# How far must we search for a Thue–Morse factor?

Leave both the length `l` and the number of candidate starts `b` free.

    Ax,k Es ((k<=s & s<k+b) & Au u<l => T[s+u]=T[x+u])

The answer is a two-track automaton. Two boundary inputs per scale suffice
to read off the exact threshold, since shortening the factor or increasing
the search window can only help. The final theorem uses the recursive word.
-/

namespace Examples.Windows

open WalnutLean ThueMorse WindowsData

/-- Every length-`l` factor starts at least once in every `b` consecutive positions. -/
def Covers (l b : Nat) : Prop :=
  ∀ x k : Nat, ∃ s : Nat, (k ≤ s ∧ s < k+b) ∧
    ∀ u : Nat, u < l → thueMorse (s+u) = thueMorse (x+u)

theorem Covers.mono {l b l' b' : Nat} (h : Covers l b) (hl : l' ≤ l) (hb : b ≤ b') :
    Covers l' b' := by
  intro x k
  obtain ⟨s, ⟨hs, he⟩, e⟩ := h x k
  exact ⟨s, ⟨hs, by omega⟩, fun u hu => e u (by omega)⟩

private theorem pad : m20.step m20.start (blank _) = m20.start := by rfl

private theorem test (l b : Nat) : Covers l b ↔ m20.accept (m20.pairState b l) = true := by
  have h := Machine.Recognizes.pair_iff (P := fun b l =>
    ∀ x k : Nat, ∃ s : Nat, (k ≤ s ∧ s < k+b) ∧
      ∀ u : Nat, u < l → wordT.get (s+u) = wordT.get (x+u)) query_spec pad b l
  simpa only [Covers, same_letter (M := wordT) (by decide +kernel)] using h.symm

private theorem step {x y s x' y' t : Nat} (h : m20.pairState x y = s) (a b : Bool)
    (hx : x' = 2*x + a.toNat) (hy : y' = 2*y + b.toNat)
    (ht : m20.step s (pairCol a b) = t) : m20.pairState x' y' = t := by
  rw [hx, hy, Machine.pair_append pad, h, ht]

/-- Appending one column moves from one power of two to the next.
States 4 and 8 accept. State 9 is the rejecting sink. -/
private theorem boundaries (r : Nat) :
    let q := 2^r
    m20.pairState (9*q) (2*q) = 8 ∧
    m20.pairState (9*q) (2*q+1) = 4 ∧
    m20.pairState (9*q-1) q = 8 ∧
    m20.pairState (9*q-1) (q+1) = 4 ∧
    m20.pairState (9*q-1) (q+2) = 9 := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    obtain ⟨a, _, c, d, _⟩ := ih
    have pos := Nat.two_pow_pos r
    dsimp only
    rw [Nat.pow_succ]
    refine ⟨step a false false ?_ ?_ rfl, step a false true ?_ ?_ rfl,
      step c true false ?_ ?_ rfl, step c true true ?_ ?_ rfl, step d true false ?_ ?_ rfl⟩
    all_goals simp <;> omega

/-- Exact threshold on each interval of lengths. The upper bound is checked
at the longest length, the lower bound at the shortest. -/
theorem scale (r l b : Nat) (lo : 2^r + 2 ≤ l) (hi : l ≤ 2*2^r + 1) :
    Covers l b ↔ 9*2^r ≤ b := by
  obtain ⟨_, h, _, _, e⟩ := boundaries r
  constructor
  · intro ok
    apply Nat.le_of_not_lt
    intro small
    have bad := (test _ _).mp (ok.mono lo (b' := 9*2^r - 1) (by omega))
    rw [e] at bad
    exact Bool.false_ne_true bad
  · intro enough
    have ok : Covers (2*2^r+1) (9*2^r) := by
      rw [test, h]
      rfl
    exact ok.mono hi enough

/-- Number of candidate starts needed. For a nonempty factor, the
corresponding length of the segment containing every factor is
`width l + l - 1`. -/
def width (l : Nat) : Nat :=
  if l = 0 then 1 else if l = 1 then 3 else if l = 2 then 8
  else 9 * 2 ^ (l-2).log2

private theorem small (l n : Nat) (yes : Covers l n) (no : ¬ Covers l (n-1)) (b : Nat) :
    Covers l b ↔ n ≤ b := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro lt
    exact no (h.mono (Nat.le_refl _) (by omega))
  · exact fun h => yes.mono (Nat.le_refl _) h

theorem optimal (l b : Nat) : Covers l b ↔ width l ≤ b := by
  match l with
  | 0 => exact small 0 1 (by rw [test]; decide +kernel) (by rw [test]; decide +kernel) b
  | 1 => exact small 1 3 (by rw [test]; decide +kernel) (by rw [test]; decide +kernel) b
  | 2 => exact small 2 8 (by rw [test]; decide +kernel) (by rw [test]; decide +kernel) b
  | n+3 =>
    have lo := Nat.log2_self_le (n := n+3-2) (by omega)
    have hi : n+3-2 < 2^((n+3-2).log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at hi
    exact scale (n+3-2).log2 (n+3) b (by omega) (by omega)

/-- No slope below nine works, even with an arbitrary additive constant.
Write the proposed bound as `(a*l+c)/d`. -/
theorem no_smaller_slope (a c d : Nat) (lt : a < 9*d) :
    ∃ l : Nat, ¬ Covers l ((a*l+c)/d) := by
  let r := 2*a+c
  let q := 2^r
  have large : 2*a+c < q := Nat.lt_two_pow_self
  refine ⟨q+2, ?_⟩
  intro h
  have window : 9*q ≤ (a*(q+2)+c)/d := (scale r _ _ (Nat.le_refl _)
    (show q+2 ≤ 2*q+1 by omega)).mp h
  have upper := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mp window
  rw [Nat.mul_assoc, Nat.mul_comm q d, ← Nat.mul_assoc, Nat.mul_add] at upper
  have lower := Nat.mul_le_mul_right q (show a+1 ≤ 9*d from lt)
  rw [Nat.add_mul, Nat.one_mul] at lower
  omega

end Examples.Windows
