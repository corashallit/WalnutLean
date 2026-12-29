import Examples.Separation
import Examples.Guard

/-!
# When changing direction cannot suffice

Consider the projection of Witness r x y ∧ Guard.Test r z along y. Its source
has a quadratic-size implementation and its answer a linear one. Every
successful prefix or suffix certificate for that projection has exponential
size. Move the test on z outside the quantifier and the same checkers
have a linear number of nodes to inspect.
-/

namespace Examples.Factoring

open WalnutLean Examples.PrefixBound Examples.ProjectionLimits
open Examples.Histories (M)

def Relation (r : Nat) (A : Machine 3 Nat) : Prop :=
  A.Recognizes (fun v => Witness r (v 1) (v 0) ∧ Guard.Test r (v 2))

def Answer (r : Nat) (B : Machine 2 Nat) : Prop :=
  B.Recognizes (fun v => Guard.Test r (v 1))

/-- Factoring out the test on z lets us reuse the r+3 node suffix proof. -/
theorem factor (r x z : Nat) :
    (∃ y, Witness r x y ∧ Guard.Test r z) ↔ Guard.Test r z := by
  rw [exists_and_right, and_iff_right (Separation.via_suffix r x)]

private theorem high {n : Nat} (w : Word n) :
    values (w.map fill) (Fin.last n) = 0 := by
  induction w using snocInduction with
  | nil => rfl
  | snoc w a ih =>
    simp [ih, digit, fill, Nat.testBit_lt_two_pow a.isLt]

private theorem low {n : Nat} (w : Word n) (i : Fin n) :
    values (w.map fill) i.castSucc = values w i := by
  induction w using snocInduction with
  | nil => rfl
  | snoc w a ih => simp [ih, digit, fill]

variable {r : Nat} {A : Machine 3 Nat} {B : Machine 2 Nat} {ps : List (List Bool)}

theorem prefix_bound (ha : Relation r A) (hb : Answer r B) {g : Machine.Lower 2}
    (ok : A.backward B g ps = true) : M (r+3) ≤ g.size := by
  have slice_true (w : Word 1) : B.accepts (w.map fill) := by
    rw [hb]
    change Guard.Test r (values (w.map fill) (Fin.last 1))
    rw [high]
    exact Guard.zero r
  have slice_source : Correct r (A.pre fill) := by
    intro w
    have hw : (A.pre fill).accepts w ↔ A.accepts (w.map fill) := by
      rw [Machine.accepts, Machine.run_pre]; rfl
    rw [hw, ha]
    change (Witness r (values (w.map fill) (1 : Fin 2).castSucc)
      (values (w.map fill) (0 : Fin 2).castSucc) ∧
      Guard.Test r (values (w.map fill) (Fin.last 2))) ↔ _
    rw [low, low, high, and_iff_left (Guard.zero r)]
  obtain ⟨h, e, valid⟩ := slice slice_true ok
  rw [← e]
  exact PrefixBound.lower slice_source valid

theorem suffix_bound (ha : Relation r A) (hb : Answer r B) {g : Machine.Suffix 2}
    (ok : A.suffix B g ps = true) : 2^(r+1) ≤ g.size := by
  apply Guard.suffix_lower hb ok
  intro w hw
  exact (hb w).mpr ((factor r _ _).mp ((Machine.Recognizes.image_iff ha w).mp hw))

/-- Lower bounds for any implementation of both languages. The sizes
    include even nodes never visited by a word. -/
def Limits (r p s : Nat) : Prop :=
  ∀ {A B}, Relation r A → Answer r B →
    (∀ {g : Machine.Lower 2} {paths}, A.backward B g paths = true → p ≤ g.size) ∧
    (∀ {g : Machine.Suffix 2} {paths}, A.suffix B g paths = true → s ≤ g.size)

theorem limits (r : Nat) : Limits r (M (r+3)) (2^(r+1)) :=
  fun ha hb => ⟨fun h => prefix_bound ha hb h, fun h => suffix_bound ha hb h⟩

theorem at48 : Limits 48 1618192 562949953421312 := by
  exact limits 48

-- To bound the input size, number the states of the ordinary product
-- automaton as i + (r+5)*j. Only reachable states need bounds.
private def left (r : Nat) : Machine 3 Nat :=
  (TwoDistances.source r).reindex (fun i : Fin 2 => i.castSucc)

private def right (r : Nat) : Machine 3 Nat := (Guard.word r).letter 2 0

def product (r : Nat) : Machine 3 Nat where
  start := 0
  step q a := (left r).step (q % (r+5)) a + (r+5) * (right r).step (q / (r+5)) a
  accept q := (left r).accept (q % (r+5)) && (right r).accept (q / (r+5))

private theorem small_left (r : Nat) (w : Word 3) : (left r).run w < r+5 := by
  rw [left, Machine.reindex, Machine.run_pre]
  exact TwoDistances.small _ _

private theorem decode (r : Nat) (w : Word 3) :
    (product r).run w / (r+5) = (right r).run w ∧
    (product r).run w % (r+5) = (left r).run w := by
  induction w using snocInduction with
  | nil => exact ⟨Nat.zero_div _, Nat.zero_mod _⟩
  | snoc w a ih =>
    apply (Nat.div_mod_unique (by omega : 0 < r+5)).mpr
    refine ⟨?_, small_left r _⟩
    rw [Machine.run_snoc, Machine.run_snoc, Machine.run_snoc]
    unfold product at *
    simp only [ih.1, ih.2]

theorem product_correct (r : Nat) : Relation r (product r) := by
  have h₁ := Machine.Recognizes.reindex (TwoDistances.correct r)
    (fun i : Fin 2 => i.castSucc)
  have h₂ := Binary.letter_eq (Guard.padded r) (2 : Fin 3) 0
  intro w
  change (((left r).accept ((product r).run w % (r+5)) &&
      (right r).accept ((product r).run w / (r+5))) = true) ↔ _
  rw [(decode r w).1, (decode r w).2, Bool.and_eq_true]
  exact and_congr (h₁ w) (h₂ w)

theorem small (r : Nat) :
    (∀ w, (product r).run w < (r+5)*(r+4)) ∧
    (∀ w, (Guard.answer r).run w < r+4) := by
  refine ⟨?_, Guard.small r _⟩
  intro w
  have h : (product r).run w / (r+5) < r+4 := by
    rw [(decode r w).1]
    exact Guard.small r 2 w
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r+5), Nat.mul_comm] at h
  exact h

end Examples.Factoring
