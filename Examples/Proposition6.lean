import Examples.Claim0
import Examples.Claim1
import Examples.Claim2

/-!
# The three Walnut commands in §3.5 of arXiv:2612.10148

Each generated theorem uses the indices in the corresponding command.
Here we state all three conclusions in terms of the length of a factor.
Lean checks that the three files use the same word.
-/

namespace Examples.Proposition6

def Period {α : Type} (a : Nat → α) (i len p : Nat) : Prop :=
  ∀ u, i ≤ u → u+p < i+len → a u = a (u+p)

def Statement {α : Type} (a : Nat → α) : Prop :=
  (∀ i p, 1 ≤ p → ¬ Period a i (2*p) p) ∧
  (∀ i p, 6 ≤ p → ¬ Period a i (2*p-3) p) ∧
  (∀ bound, ∃ i p, bound < p ∧ Period a i (2*p-4) p)

theorem checked : Statement Claim0.wordH8.get := by
  refine ⟨?_, ?_, ?_⟩
  · intro i p hp h
    exact Claim0.query ⟨i, p, hp, fun u hu => h u hu.1 (by omega)⟩
  · intro i p hp h
    exact Claim1.query ⟨i, p, hp, fun u hu => h u hu.1 (by omega)⟩
  · intro bound
    obtain ⟨i, p, hp, h⟩ := Claim2.query (bound+5)
    exact ⟨i, p, by omega, fun u hu he => h u ⟨hu, by omega⟩⟩

end Examples.Proposition6
