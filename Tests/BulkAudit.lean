import Examples.Bulk4

open WalnutLean WalnutLean.Bulk Examples.Bulk4

-- Exercise the balanced hex reader well past its leaf size.
example : (mask% "0102030405060708090abcdef01234567890") =
    0x0102030405060708090abcdef01234567890 := by rfl

-- The zero column is 0,2,3,5,7,8,10,11,0,2,3,5,7 in Walnut's order.
example : (List.range 13).map (read rows.zero) =
    [0,2,3,5,7,8,10,11,0,2,3,5,7] := by decide +kernel

-- The check includes the range, even where high address bits are absent.
example : check 3 [.fromAbove 1 4] [4, 6] = false := by decide +kernel
example : check 3 [] [2] = false := by decide +kernel
example : check 3 [] [4, 2] = true := by decide +kernel

-- Exchange endpoints may overlap. The upper endpoint takes priority.
example : (List.range 4).map (route [.exchange 1 3]) = [1,0,1,3] := by decide +kernel

#print axioms WalnutLean.Bulk.lookup
#print axioms WalnutLean.Bulk.project
#print axioms Examples.BulkMinimum.lower
#print axioms Examples.Bulk4.query_spec
#print axioms Examples.Bulk4.minimum_graph
