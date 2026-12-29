import HankelEight.Auto8
import Examples.Distribution

/-!
# Transfer the H8 result to the original definitions

Run `python3 scripts/bridge.py path/to/HankelEight.zip` after building
`Examples.Distribution`. We use Construction and Auto8 from the paper supplement.
The proofs about repetitions are independent of its Reps8 module.
-/

namespace Integration

open Hankel Hankel.Auto8 WalnutLean Examples.HankelData Examples.Locations

private theorem edges : ∀ q : Fin 22, ∀ b : Bool,
    wordH8.step q.val b.toNat = (delta q b).val := by decide +kernel

private theorem outputs : ∀ q : Fin 22,
    (wordH8.output q.val : Int) = result q := by decide +kernel

private theorem canonical (n : Nat) :
    ∃ w : List Bool, w.foldl next 0 = n ∧ wordH8.state n = (trace w).val := by
  by_cases h : n = 0
  · subst n
    exact ⟨[], rfl, Binary.state_zero _⟩
  obtain ⟨w, hw, hs⟩ := canonical (n/2)
  refine ⟨w ++ [low n], ?_, ?_⟩
  · rw [List.foldl_append, hw, List.foldl_cons, List.foldl_nil]
    have hh := low_split n
    cases ht : low n <;> rw [ht] at hh <;> simpa [next] using hh
  · have hs' := Binary.state_append wordH8_padded (n/2) (low n).toNat
      (by cases low n <;> decide)
    rw [low_split, hs, edges] at hs'
    rw [trace, List.foldl_append]
    exact hs'
termination_by n
decreasing_by omega

/-- The packed word generates the sequence a from the paper for every n. -/
theorem h8_eq (n : Nat) : (Examples.Hankel.H8 n : Int) = Hankel.a n := by
  obtain ⟨w, hw, hs⟩ := canonical n
  rw [Examples.Hankel.H8, Binary.get, hs, outputs, table_correct, hw]

theorem paper_eq (n : Nat) : Hankel.paper n = if fold n then 1 else -1 := by
  by_cases h : n % 2 = 0
  · have t : n = 2*(n/2) := by omega
    rw [t, paper_even, fold_even, sign_eq]
    unfold low
    by_cases e : (n/2)%2 = 0
    · simp [e]
    · simp [show (n/2)%2 = 1 by omega]
  · have t : n = 2*(n/2)+1 := by omega
    rw [t, paper_odd, fold_odd]
    exact paper_eq (n/2)
termination_by n
decreasing_by omega

private theorem agree (k : Nat) : fold k = fold (k+1) ↔ paper k = paper (k+1) := by
  rw [paper_eq, paper_eq]
  cases fold k <;> cases fold (k+1) <;> decide

theorem period_iff (i len p : Nat) :
    Examples.Hankel.Period i len p ↔
      ∀ j, i ≤ j → j+p < i+len → Hankel.a j = Hankel.a (j+p) := by
  unfold Examples.Hankel.Period
  simp only [← h8_eq, Int.ofNat_inj]

/-- Exact locations, stated solely in the paper's notation. -/
theorem locations (i p : Nat) (hp : 6 ≤ p) :
    (∀ j, i ≤ j → j+p < i+(2*p-4) → Hankel.a j = Hankel.a (j+p)) ↔
    ∃ k r, Hankel.paper k = Hankel.paper (k+1) ∧
      p = 2^(r+3) ∧ i = k*p + p/2 - 2 := by
  rw [← period_iff, Examples.Hankel.locations i p hp]
  simp only [agree]

theorem upper (i p : Nat) (hp : 6 ≤ p) :
    ¬ ∀ j, i ≤ j → j+p < i+(2*p-3) → Hankel.a j = Hankel.a (j+p) := by
  rw [← period_iff]
  exact Examples.Hankel.upper i p hp

theorem squarefree (i p : Nat) (hp : 1 ≤ p) :
    ¬ ∀ j, i ≤ j → j+p < i+2*p → Hankel.a j = Hankel.a (j+p) := by
  rw [← period_iff]
  exact Examples.Hankel.squarefree i p hp

theorem unbounded (n : Nat) :
    ∃ i p, n < p ∧ ∀ j, i ≤ j → j+p < i+(2*p-4) → Hankel.a j = Hankel.a (j+p) := by
  obtain ⟨i, p, h, hp⟩ := Examples.Hankel.unbounded n
  exact ⟨i, p, h, (period_iff _ _ _).mp hp⟩

/-- One starting position in each aligned block of 2p indices. -/
theorem one_per_block (t p : Nat) (hp : 8 ≤ p) (hpow : ∃ r : Nat, p = 2^r) :
    ∃ i, 2*t*p ≤ i ∧ i < (2*t+2)*p ∧
      (∀ j, i ≤ j → j+p < i+(2*p-4) → Hankel.a j = Hankel.a (j+p)) ∧
      ∀ l, 2*t*p ≤ l → l < (2*t+2)*p →
        (∀ j, l ≤ j → j+p < l+(2*p-4) → Hankel.a j = Hankel.a (j+p)) → l = i := by
  simp only [← period_iff]
  exact Examples.Hankel.one_per_block t p hp hpow

theorem least_period (i p : Nat) (hp : 8 ≤ p) (q : Nat) (hq : 1 ≤ q)
    (h : ∀ j, i ≤ j → j+q < i+(2*p-4) → Hankel.a j = Hankel.a (j+q)) : p ≤ q :=
  Examples.Hankel.least_period i p hp q hq ((period_iff _ _ _).mpr h)

#print axioms one_per_block
#print axioms least_period
#print axioms locations
#print axioms upper
#print axioms squarefree
#print axioms unbounded

end Integration
