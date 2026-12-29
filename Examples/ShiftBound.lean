import Examples.ShiftSpec
import Examples.ShiftUse

/-! The counting lower bound applies to the actual Walnut table. -/

namespace Examples.ShiftBound

open WalnutLean Examples.PrefixBound Examples.ThueMorse Examples.Shift26

theorem table_correct : Correct 26 m10 :=
  ShiftSpec.normalized 26 (T := wordT) (by decide +kernel) m10_spec

theorem prefix_minimum {g : Machine.Lower 1} {paths : List (List Bool)}
    (ok : m10.backward m11 g paths = true) : 3329 ≤ g.size :=
  at26 table_correct ok

theorem suffix_minimum {g : Machine.Suffix 1} {paths : List (List Bool)}
    (ok : m10.suffix m11 g paths = true) : 29 ≤ g.size :=
  Examples.SuffixMinimum.lower table_correct ok

end Examples.ShiftBound
