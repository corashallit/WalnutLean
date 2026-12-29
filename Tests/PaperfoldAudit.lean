import Examples.Paperfold

open Examples.PaperfoldData Examples.Paperfold

-- Independent transcription of the eight targets and four outputs per table.
example : (List.range 4).map (fun s => (wordOld.step s 0, wordOld.step s 1, wordOld.output s)) =
    [(0,1,0), (0,2,0), (3,2,1), (3,1,1)] := by decide +kernel
example : (List.range 4).map (fun s => (wordP.step s 0, wordP.step s 1, wordP.output s)) =
    [(0,1,0), (2,1,0), (0,3,1), (2,3,1)] := by decide +kernel

example (i j n : Nat) : SameBlock wordOld (i+1) (j+1) n ↔ SameBlock wordP i j n :=
  transfer i j n

#print axioms Examples.PaperfoldData.query
#print axioms Examples.Paperfold.align
#print axioms Examples.Paperfold.differs
#print axioms Examples.Paperfold.transfer
#print axioms Examples.Paperfold.signed
