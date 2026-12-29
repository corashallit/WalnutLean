import WalnutLean.Digits

/-!
# Certifying a determinization by unions of suffix sets

The alphabet, the states and the set of indices can be arbitrary types.
Take one set of NFA states for every retained suffix, including the empty
word. The preimage of a set under a letter may be a union of several
retained sets. The deterministic state after a prefix records which sets
can be reached by that prefix.

The two uses of a suffix are separate. Closure under preimages proves the
language equality. A word witnessing each set proves that two different
reachable vectors really are distinguishable.
-/

namespace WalnutLean.UnionBasis

structure Automaton (α Q : Type) where
  start : Q
  edge : Q → α → Q → Prop
  final : Q → Prop

variable {α Q I : Type}

def Automaton.pre (A : Automaton α Q) : List α → (Q → Prop) → Q → Prop
  | [], X, q => X q
  | a :: w, X, q => ∃ t, A.edge q a t ∧ A.pre w X t

def Automaton.accepts (A : Automaton α Q) (w : List α) :=
  A.pre w A.final A.start

theorem Automaton.append (A : Automaton α Q) (u v : List α) (X : Q → Prop) (q : Q) :
    A.pre (u ++ v) X q ↔ A.pre u (A.pre v X) q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, pre, ih]

/-- For every retained set i and letter a, the indices j with term i a j
    describe a union. An empty union represents the empty set. -/
structure Basis (A : Automaton α Q) (I : Type) where
  root : I
  label : I → Q → Prop
  term : I → α → I → Prop
  terminal : label root = A.final
  decompose : ∀ i a q, A.pre [a] (label i) q ↔ ∃ j, term i a j ∧ label j q

namespace Basis

variable {A : Automaton α Q} (B : Basis A I)

def step (x : I → Prop) (a : α) (i : I) : Prop :=
  ∃ j, B.term i a j ∧ x j

def start (i : I) := B.label i A.start

def run (u : List α) := u.foldl B.step B.start

private theorem distribute (u : List α) (a : α) (i : I) (q : Q) :
    A.pre u (A.pre [a] (B.label i)) q ↔
      ∃ j, B.term i a j ∧ A.pre u (B.label j) q := by
  induction u generalizing q with
  | nil => exact B.decompose i a q
  | cons b u ih =>
    rw [Automaton.pre]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨j, hj, h⟩ := (ih t).mp h
      exact ⟨j, hj, t, ht, h⟩
    · rintro ⟨j, hj, t, ht, h⟩
      exact ⟨t, ht, (ih t).mpr ⟨j, hj, h⟩⟩

theorem entry (u : List α) (i : I) :
    B.run u i ↔ A.pre u (B.label i) A.start := by
  induction u using snocInduction generalizing i with
  | nil => rfl
  | snoc u a ih =>
    rw [Automaton.append, B.distribute]
    have e : B.run (u ++ [a]) = B.step (B.run u) a := by
      simp [run, List.foldl_append]
    rw [e, step]
    simp only [ih]

theorem correct (w : List α) : B.run w B.root ↔ A.accepts w := by
  rw [B.entry, B.terminal]
  rfl

/-- Every retained set is the exact preimage of the final states under
    some word. This holds when the search adds only fresh preimages. -/
def witnessed : Prop := ∀ i, ∃ w, B.label i = A.pre w A.final

theorem residuals (hw : B.witnessed) (u v : List α) :
    B.run u = B.run v ↔ ∀ w, A.accepts (u ++ w) ↔ A.accepts (v ++ w) := by
  constructor
  · intro e w
    rw [← B.correct, ← B.correct, run, run, List.foldl_append, List.foldl_append]
    unfold run at e
    rw [e]
  · intro eq
    funext i
    obtain ⟨w, hw'⟩ := hw i
    apply propext
    rw [B.entry, B.entry, hw', ← Automaton.append, ← Automaton.append]
    exact eq w

/-- Any deterministic recognizer has to distinguish distinct reachable
    vectors. This needs no finiteness assumption on its state type. -/
theorem necessary (hw : B.witnessed) {S : Type} (s : S) (δ : S → α → S)
    (accept : S → Prop) (eq : ∀ w, A.accepts w ↔ accept (w.foldl δ s))
    {u v : List α} (same : u.foldl δ s = v.foldl δ s) : B.run u = B.run v := by
  apply (B.residuals hw u v).mpr
  intro w
  rw [eq, eq, List.foldl_append, List.foldl_append, same]

end Basis
end WalnutLean.UnionBasis
