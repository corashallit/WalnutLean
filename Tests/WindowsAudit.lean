import Examples.Windows

open Examples.Windows

#print axioms optimal
#print axioms no_smaller_slope

example : Covers 34 288 := (optimal 34 288).mpr (by decide +kernel)
example : ¬ Covers 34 287 := by rw [optimal]; decide +kernel
example : Covers 65 288 := (optimal 65 288).mpr (by decide +kernel)
example : ¬ Covers 66 288 := by rw [optimal]; decide +kernel
