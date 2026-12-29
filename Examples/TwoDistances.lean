import Examples.PrefixBound

/-!
# A linear-size source for the two-distance projection

Before seeing a hidden 1 the machine stores whether P 0 holds (states 0
and 1). At the first hidden 1, that answer after the current visible bit
must be yes. Then we count trailing zeros. State 2+i means the hidden
value is 2^i and P i holds. State r+4 rejects forever.
-/

namespace Examples.TwoDistances

open WalnutLean Examples.StateBound Examples.PrefixBound

def phase (q d : Nat) : Nat := if d = 1 ∧ q = 0 then 1 else 0

def next (r q d b : Nat) : Nat :=
  if q < 2 then
    if b = 0 then phase q d else if phase q d = 0 then 2 else r+4
  else if b = 0 ∧ q < r+4 then q+1 else r+4

def source (r : Nat) : Machine 2 Nat where
  start := 0
  step q a := next r q (digit a 1) (digit a 0)
  accept q := q == r+2 || q == r+3

private def Inv (r x y q : Nat) : Prop :=
  q < r+5 ∧ (q < 2 ↔ y = 0) ∧ (y = 0 → (q = 0 ↔ P 0 x)) ∧
  ∀ i, i ≤ r+1 → (q = i+2 ↔ y = 2^i ∧ P i x)

private theorem lift (r x y q d b : Nat) (hd : d < 2) (hb : b < 2) (h : Inv r x y q) :
    Inv r (2*x+d) (2*y+b) (next r q d b) := by
  have small : phase q d < 2 := by unfold phase; split <;> omega
  have first (e : y = 0) : phase q d = 0 ↔ P 0 (2*x+d) := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact iff_of_true (by simp [phase]) (yes x)
    · simp [phase, odd_zero, h.2.2.1 e]
  have ht := h.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold next
    split <;> split <;> try split
    all_goals omega
  · unfold next
    split <;> split <;> try split
    all_goals omega
  · intro e
    rw [next, if_pos (by omega), if_pos (by omega)]
    exact first (by omega)
  · intro i hi
    cases i with
    | zero =>
      rw [Nat.pow_zero]
      by_cases hy : y = 0
      · rw [next, if_pos (ht.mpr hy)]
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · rw [if_pos rfl]
          exact iff_of_false (by omega) (fun h => by omega)
        · rw [if_neg (by decide), ← first hy]
          split <;> omega
      · rw [next, if_neg (mt ht.mp hy)]
        split <;> omega
    | succ i =>
      have step : P (i+1) (2*x+d) ↔ P i x := by
        rw [half, show (2*x+d)/2 = x by omega]
      have age := h.2.2.2 i (by omega)
      have now : next r q d b = (i+1)+2 ↔ q = i+2 ∧ b = 0 := by
        unfold next
        split <;> split <;> try split
        all_goals omega
      have eq : 2*y+b = 2^i*2 ↔ y = 2^i ∧ b = 0 := by omega
      rw [now, age, step, Nat.pow_succ, eq]
      exact ⟨fun ⟨⟨u, v⟩, z⟩ => ⟨⟨u, z⟩, v⟩, fun ⟨⟨u, z⟩, v⟩ => ⟨⟨u, v⟩, z⟩⟩

private theorem invariant (r : Nat) (w : Word 2) :
    Inv r (values w 1) (values w 0) ((source r).run w) := by
  induction w using snocInduction with
  | nil =>
    change Inv r 0 0 0
    refine ⟨by omega, iff_of_true (by decide) rfl,
      fun _ => iff_of_true rfl (yes 0), ?_⟩
    intro i _
    have := Nat.two_pow_pos i
    omega
  | snoc w a ih =>
    rw [Machine.run_snoc, values_snoc, values_snoc]
    exact lift _ _ _ _ _ _ (digit_lt _ _) (digit_lt _ _) ih

theorem small (r : Nat) (w : Word 2) : (source r).run w < r+5 := (invariant r w).1

theorem correct (r : Nat) : Correct r (source r) := by
  intro w
  have ages := (invariant r w).2.2.2
  change (((source r).run w == r+2 || (source r).run w == r+3) = true) ↔ _
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, ages r (by omega), ages (r+1) (by omega)]
  rfl

end Examples.TwoDistances
