import Examples.Factoring
import Examples.Guard48Data
import Examples.ThueMorse

/-! Match the generated query to the lower bounds for the unaltered projection. -/

namespace Examples.Guard48

open WalnutLean Examples.Guard48Data Examples.Factoring Examples.PrefixBound

private theorem same_guard (z : Nat) : wordG.get z = 0 ↔ Guard.Test 48 z := by
  let M := (Guard.word 48).letter (0 : Fin 1) 0
  have h : M.Recognizes (fun v => wordG.get (v 0) = 0) :=
    (Binary.letter_eq wordG_padded 0 0).transfer M
      ⟨52, fun i => (i, i), M.step⟩ (by decide +kernel)
  have h' : M.Recognizes (fun v => Guard.Test 48 (v 0)) :=
    Binary.letter_eq (Guard.padded 48) 0 0
  obtain ⟨w, hw⟩ := exists_word (n := 1) (fun _ => z)
  have eq := (h w).symm.trans (h' w)
  rw [hw] at eq
  exact eq

def Formula (x y z : Nat) : Prop :=
  ((y = 281474976710656 ∨ y = 562949953421312) ∧
    wordT.get x ≠ wordT.get (x+y)) ∧ wordG.get z = 0

theorem meaning (x y z : Nat) : Formula x y z ↔ Witness 48 x y ∧ Guard.Test 48 z := by
  have par : ThueMorse.IsParity wordT := by decide +kernel
  rw [Formula, same_guard, ne_eq, ThueMorse.same_letter par]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨e | e, h⟩
    · exact .inl ⟨e, by rw [e] at h; exact h⟩
    · exact .inr ⟨e, by rw [e] at h; exact h⟩
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact ⟨.inl e, by rw [e]; exact h⟩
    · exact ⟨.inr e, by rw [e]; exact h⟩

theorem answer : Answer 48 m13 := by
  intro w
  rw [query_spec]
  change (∃ y, Formula (values w 0) y (values w 1)) ↔ _
  simp only [meaning, factor]

theorem cost {A : Machine 3 Nat}
    (ha : A.Recognizes (fun v => Formula (v 1) (v 0) (v 2))) :
    (∀ {g : Machine.Lower 2} {ps}, A.backward m13 g ps = true → 1618192 ≤ g.size) ∧
    (∀ {g : Machine.Suffix 2} {ps}, A.suffix m13 g ps = true → 562949953421312 ≤ g.size) :=
  at48 (fun w => (ha w).trans (meaning _ _ _)) answer

end Examples.Guard48
