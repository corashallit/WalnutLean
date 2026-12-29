import Examples.StateOptimal
import Examples.DirectConverse
import Examples.Distances
import Examples.ShiftUse
import Examples.ShiftBound
import Examples.Separation

open Examples.ThueMorse

-- Each pair is checked against precisely the same statement.
example (x : Nat) : ∃ y : Nat, (y = 67108864 ∨ y = 134217728) ∧
    thueMorse x ≠ thueMorse (x+y) := Examples.Direct.shift26 x
example (x : Nat) : ∃ y : Nat, (y = 67108864 ∨ y = 134217728) ∧
    thueMorse x ≠ thueMorse (x+y) := Examples.ShiftUse.shift26 x

private def Classification (h : Nat) :=
  (∀ x : Nat, thueMorse x ≠ thueMorse (x+h) ∨ thueMorse x ≠ thueMorse (x+2*h)) ↔
    ∃ r : Nat, h = 2^r

example (h : Nat) : Classification h := Examples.Direct.characterize h
example (h : Nat) : Classification h := Examples.Distances.characterize h

#check Examples.Shift28.query
#check Examples.StateBound.million
#check Examples.StateBound.optimal_correct
#print axioms Examples.Shift28.query
#print axioms Examples.StateBound.million
#print axioms Examples.StateBound.optimal_correct
#print axioms Examples.Direct.shift26
#print axioms Examples.ShiftUse.shift26
#print axioms Examples.Direct.characterize
#print axioms Examples.Distances.characterize
#check Examples.ShiftBound.prefix_minimum
#check Examples.ShiftBound.suffix_minimum
#check Examples.Separation.exact_sizes
#check Examples.Separation.at100
#print axioms Examples.ShiftBound.prefix_minimum
#print axioms Examples.ShiftBound.suffix_minimum
#print axioms Examples.Separation.exact_sizes
#print axioms Examples.Separation.at100
#print axioms Examples.Separation.exponential
#print axioms Examples.Separation.padding
#print axioms Examples.Separation.via_prefix
#print axioms Examples.Separation.via_suffix
