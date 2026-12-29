import Examples.Shift28
import Examples.ThueMorse

/-!
# Which steps avoid monochromatic three-term progressions in Thue–Morse?

The Walnut command leaves h free. Its answer automaton counts ones in h,
stopping at two. We interpret that automaton once for all step sizes.
-/

namespace Examples.Distances

open WalnutLean Examples.ThueMorse Examples.Shift28.Family

private def Power (n : Nat) : Prop := ∃ r : Nat, n = 2^r

private theorem power_step (n d : Nat) (hd : d < 2) :
    Power (2*n+d) ↔ (Power n ∧ d = 0) ∨ (n = 0 ∧ d = 1) := by
  constructor
  · rintro ⟨r, e⟩
    cases r with
    | zero => rw [Nat.pow_zero] at e; right; omega
    | succ r =>
      rw [Nat.pow_succ] at e
      exact .inl ⟨⟨r, by omega⟩, by omega⟩
  · rintro (⟨⟨r, rfl⟩, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨r+1, by rw [Nat.pow_succ]; omega⟩
    · exact ⟨0, rfl⟩

private theorem invariant (w : Word 1) :
    m12.run w < 3 ∧ (m12.run w = 0 ↔ values w 0 = 0) ∧
    (m12.run w = 1 ↔ Power (values w 0)) := by
  have step : ∀ q : Fin 3, ∀ a : Col 1,
      m12.step q.val a < 3 ∧
      (m12.step q.val a = 0 ↔ q.val = 0 ∧ digit a 0 = 0) ∧
      (m12.step q.val a = 1 ↔
        (q.val = 1 ∧ digit a 0 = 0) ∨ (q.val = 0 ∧ digit a 0 = 1)) := by decide +kernel
  induction w using snocInduction with
  | nil =>
    refine ⟨by decide +kernel, Iff.rfl, ⟨fun e => False.elim (Nat.zero_ne_one e), ?_⟩⟩
    rintro ⟨r, h⟩
    have := Nat.two_pow_pos r
    rw [values_nil] at h
    omega
  | snoc w a ih =>
    rw [Machine.run_snoc, values_snoc, power_step _ _ (digit_lt _ _)]
    obtain ⟨lt, hz, ho⟩ := step ⟨m12.run w, ih.1⟩ a
    simp only [ih.2.1, ih.2.2] at hz ho
    exact ⟨lt, hz.trans (by omega), ho⟩

/-- Exactly the powers of two avoid a monochromatic triple at every start. -/
theorem characterize (h : Nat) :
    (∀ x : Nat, thueMorse x ≠ thueMorse (x+h) ∨ thueMorse x ≠ thueMorse (x+2*h)) ↔
      ∃ r : Nat, h = 2^r := by
  obtain ⟨w, hw⟩ := exists_word (n := 1) (fun _ => h)
  have spec := query_spec w
  have hits : ∀ q : Fin 3, m12.accept q.val = true ↔ q.val = 1 := by decide +kernel
  have h1 := invariant w
  have good := (hits ⟨m12.run w, h1.1⟩).trans h1.2.2
  have result := spec.symm.trans good
  simpa only [hw, ne_eq, same_letter (M := wordT) (by decide +kernel), Power] using result

end Examples.Distances
