import WalnutLean.Replay
import WalnutLean.Suffix

/-!
# Prove that a whole family of certificates passes the Boolean checker

Generated proofs can reduce a concrete check by computation. When the
graph size is a variable, use these introduction rules to prove the same
local conditions symbolically.
-/

namespace WalnutLean

variable {n : Nat} {S : Type}

theorem Cover.check_intro {g : Cover n S} {ok : S → Bool} {step : S → Col n → S → Bool}
    (size : 0 < g.size)
    (good : ∀ i, i < g.size → ok (g.label i) = true)
    (closed : ∀ i, i < g.size → ∀ a,
      g.edge i a < g.size ∧ step (g.label i) a (g.label (g.edge i a)) = true) :
    g.check ok step = true := by
  rw [Cover.check, Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le size, every_intro ?_⟩
  intro i hi
  rw [Bool.and_eq_true, allCols]
  refine ⟨good i hi, every_intro ?_⟩
  intro j _
  have h := closed i hi ⟨j % 2^n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq_true_of_le h.1, h.2⟩

private theorem hit {A : Machine (n+1) Nat} {a : Col n} {qs : List Nat} {q : Nat}
    {b : Bool} (h : q ∈ qs) :
    (A.successors a qs).testBit (A.step q (pushBit a b)) = true := by
  induction qs with
  | nil => simp at h
  | cons t ts ih =>
    rw [Machine.successors, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · left
      cases b <;> simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    · exact .inr (ih h)

theorem Machine.backward_intro {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Lower n} {paths : List (List Bool)}
    (size : 0 < g.size)
    (root : g.label 0 = (B.start, paths.map fun p => A.run (hidden n p)))
    (good : ∀ i, i < g.size → B.accept (g.label i).1 = true →
      ∃ q ∈ (g.label i).2, A.accept q = true)
    (closed : ∀ i, i < g.size → ∀ a,
      g.edge i a < g.size ∧
      B.step (g.label i).1 a = (g.label (g.edge i a)).1 ∧
      ∀ q ∈ (g.label (g.edge i a)).2, ∃ t ∈ (g.label i).2, ∃ b,
        A.step t (pushBit a b) = q) :
    A.backward B g paths = true := by
  rw [Machine.backward, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨root, Cover.check_intro size ?_ ?_⟩
  · intro i hi
    rw [Bool.or_eq_true, List.any_eq_true]
    cases e : B.accept (g.label i).1 with
    | false => exact .inl rfl
    | true => exact .inr (good i hi e)
  · intro i hi a
    obtain ⟨lt, e, step⟩ := closed i hi a
    refine ⟨lt, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr e, List.all_eq_true.mpr ?_⟩⟩
    intro q hq
    obtain ⟨t, ht, b, rfl⟩ := step q hq
    exact hit ht

theorem Machine.suffix_intro {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Suffix n} {paths : List (List Bool)}
    (size : 0 < g.size)
    (emptyBad : ∀ q ∈ (g.label 0).1, B.accept q = false)
    (emptyGood : ∀ q ∈ (g.label 0).2, A.accept q = true)
    (good : ∀ i, i < g.size → B.start ∈ (g.label i).1 ∨
      ∃ p ∈ paths, A.run (hidden n p) ∈ (g.label i).2)
    (closed : ∀ i, i < g.size → ∀ a,
      g.edge i a < g.size ∧
      (∀ q ∈ (g.label (g.edge i a)).1, B.step q a ∈ (g.label i).1) ∧
      ∀ q ∈ (g.label (g.edge i a)).2, ∃ b, A.step q (pushBit a b) ∈ (g.label i).2) :
    A.suffix B g paths = true := by
  rw [Machine.suffix, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.all_eq_true]
  refine ⟨⟨fun q h => (Bool.not_eq_true' _).mpr (emptyBad q h), emptyGood⟩,
    Cover.check_intro size ?_ ?_⟩
  · intro i hi
    simpa only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] using good i hi
  · intro i hi a
    obtain ⟨lt, h, e⟩ := closed i hi a
    refine ⟨lt, Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun q hq =>
      Machine.stateBits_spec.mpr (h q hq)), List.all_eq_true.mpr ?_⟩⟩
    intro q hq
    obtain ⟨b, hb⟩ := e q hq
    apply Bool.or_eq_true_iff.mpr
    cases b with
    | false => exact .inl (Machine.stateBits_spec.mpr hb)
    | true => exact .inr (Machine.stateBits_spec.mpr hb)

end WalnutLean
