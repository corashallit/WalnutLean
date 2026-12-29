import WalnutLean.Machine

/-!
# Helpers for generated proofs

Large finite certificates can be checked in independent pieces to bound
the kernel's working set. Logical equivalences let us expose the original
quantifiers, implications and disjunctions in the public theorem.
-/

namespace WalnutLean

private theorem every_intro {n : Nat} {f : Nat → Bool}
    (h : ∀ i, i < n → f i = true) : every n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every, Bool.and_eq_true]
    exact ⟨h _ (by omega), ih (fun i hi => h i (by omega))⟩

/-- Check the rows in the half-open range [start,start+len). -/
def Piece (start len : Nat) (f : Nat → Bool) :=
  every len (fun i => f (i+start))

theorem pieces {n : Nat} {f : Nat → Bool}
    (h : Piece 0 n f = true) : every n f = true := h

theorem Piece.split {s n : Nat} {f : Nat → Bool} (k : Nat)
    (a : Piece s k f = true) (b : Piece (s+k) (n-k) f = true) : Piece s n f = true := by
  apply every_intro
  intro i hi
  by_cases h : i < k
  · exact every_spec a i h
  · have t := every_spec b (i-k) (by omega)
    rw [show i-k+(s+k) = i+s by omega] at t
    exact t

theorem Piece.halve {s n : Nat} {f : Nat → Bool}
    (a : Piece s (n/2) f = true) (b : Piece (s+n/2) (n-n/2) f = true) :
    Piece s n f = true :=
  Piece.split (n/2) a b

namespace Logic

/-- Also available here when checking with the paper's Lean 4.19 toolchain. -/
theorem lt_sub {a b c : Nat} : a < b-c ↔ a+c < b := by omega

theorem all {P : Nat → Prop} : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x :=
  ⟨fun h ⟨x, hn⟩ => hn (h x), fun h x => Classical.byContradiction fun hn => h ⟨x, hn⟩⟩

theorem imp {P Q : Prop} : (P → Q) ↔ ¬ (P ∧ ¬ Q) :=
  ⟨fun h ⟨a, b⟩ => b (h a), fun h a => Classical.byContradiction fun b => h ⟨a, b⟩⟩

theorem disj {P Q : Prop} : (P ∨ Q) ↔ ¬ (¬ P ∧ ¬ Q) := by
  constructor
  · exact fun h ⟨x, y⟩ => h.elim x y
  · intro h
    by_cases x : P
    · exact .inl x
    · exact .inr (Classical.byContradiction fun y => h ⟨x, y⟩)

end Logic

/-- Use a proof of the normalized predicate to prove the original query.
The remaining goal is an equivalence. This includes removing the auxiliary
variables for expressions such as `H8[u+n]` and restoring the quantifiers. -/
scoped macro "walnut_query " h:term : tactic =>
  `(tactic| (
    refine Iff.mp ?_ ($h)
    simp only [exists_eq_left, Logic.all, Logic.imp, Logic.disj,
      Classical.not_not, ne_eq, Logic.lt_sub]))

end WalnutLean
