import WalnutLean

/-!
# Why the witness may need an extra column

    def lt "x<y";
    def larger "Ey x<y";

If x is 111, the smallest possible y is 1000. Guessing one hidden bit
per *visible* bit would reject 111. The second root path below reads an
extra hidden 1 while the visible number is still padded with zeros.
-/

namespace Examples.Padding
open WalnutLean

-- Walnut's two-state strict order, with missing edges sent to a third,
-- rejecting state. The bits of each column are y (low) and x (high).
def lt : Machine 2 Nat := table 2 0x2 ⟨2, 0xaa5524⟩

theorem lt_correct : lt.Recognizes (fun v => v 1 < v 0) := by
  have h := (Linear.recognizes .lt (n := 2) [(0, -1), (1, 1)] 0).transfer lt
    (pairCover 2 7 ⟨3, 0x1a8313⟩ ⟨2, 0x2964⟩ ⟨3, 0xdb6db6924924b95663088⟩)
    (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot]
  omega

-- The projection is the one-state accepting machine. Both directions
-- are checked. No step relies on a TRUE response from Walnut.
theorem larger_correct : (constant 1 true).Recognizes (fun v => ∃ y, v 0 < y) :=
  lt_correct.project (constant 1 true)
    (pairCover 2 3 ⟨2, 0x24⟩ ⟨0, 0x0⟩ ⟨2, 0xaa5524⟩)
    (lowerCover 1 1 ⟨0, 0x0⟩ ⟨2, 0x8⟩ ⟨1, 0x2⟩ ⟨0, 0x0⟩)
    [[], [true]] (by decide +kernel) (by decide +kernel)

theorem larger (x : Nat) : ∃ y, x < y :=
  ofTrue larger_correct (fun _ => x)

-- From state 1 every suffix accepts. One initial hidden 1 reaches it.
-- The opposite direction of reading needs only this single fact.
theorem suffix_correct : (constant 1 true).Recognizes (fun v => ∃ y, v 0 < y) :=
  lt_correct.projectSuffix (constant 1 true)
    (pairCover 2 3 ⟨2, 0x24⟩ ⟨0, 0x0⟩ ⟨2, 0xaa5524⟩)
    (suffixCover 1 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨1, 0x2⟩ ⟨1, 0x1⟩ ⟨0, 0x0⟩)
    [[true]] (by decide +kernel) (by decide +kernel)

end Examples.Padding
