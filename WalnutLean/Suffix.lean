import WalnutLean.Tables

/-!
# Checking a projection from right to left

The ordinary reverse inclusion certificate remembers possible hidden states
after a prefix. This version reads suffixes. It records two kinds of facts
about a suffix `w`. From a listed state of B, `w` is rejected. From a listed
state of A, some lift of `w` is accepted. Both lists can be incomplete.

At every node we require either rejection from B's start or a lift from A's
start, allowing extra hidden digits over leading visible zeros. Thus there
is no need to reverse or determinize the input automata in the Lean kernel.
-/

namespace WalnutLean

namespace Machine

variable {n : Nat}

abbrev Suffix (n : Nat) := Cover n (List Nat × List Nat)

/-- A suffix label can have hundreds of entries. Form a bit set once
    instead of scanning the whole list for every predecessor. -/
def stateBits : List Nat → Nat
  | [] => 0
  | q :: qs => (1 <<< q) ||| stateBits qs

theorem stateBits_spec {q : Nat} {qs : List Nat} :
    (stateBits qs).testBit q = true ↔ q ∈ qs := by
  induction qs with
  | nil => simp [stateBits]
  | cons t ts ih =>
    simp only [stateBits, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr eq_comm Iff.rfl

def suffix (A : Machine (n+1) Nat) (B : Machine n Nat) (g : Suffix n)
    (paths : List (List Bool)) : Bool :=
  (g.label 0).1.all (fun q => !B.accept q) &&
  (g.label 0).2.all A.accept &&
  g.check (fun s => s.1.contains B.start ||
      paths.any (fun p => s.2.contains (A.run (hidden n p))))
    (fun s a t =>
      t.1.all (fun q => (stateBits s.1).testBit (B.step q a)) &&
      t.2.all (fun q =>
        (stateBits s.2).testBit (A.step q (pushBit a false)) ||
        (stateBits s.2).testBit (A.step q (pushBit a true))))

private def Explains (A : Machine (n+1) Nat) (B : Machine n Nat) (w : Word n)
    (s : List Nat × List Nat) : Prop :=
  (∀ q ∈ s.1, B.accept (w.foldl B.step q) = false) ∧
  (∀ q ∈ s.2, ∃ u : Word (n+1), u.map dropBit = w ∧ A.accept (u.foldl A.step q) = true)

theorem suffix_sound {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Suffix n} {paths : List (List Bool)} (checked : A.suffix B g paths = true)
    {w : Word n} (hw : B.accepts w) : A.image w := by
  rw [suffix, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true] at checked
  obtain ⟨s, hs, ok⟩ := Cover.induct checked.2
    (fun v s => Explains A B v.reverse s)
    (by
      constructor
      · intro q hq
        exact (Bool.not_eq_true' _).mp (checked.1.1 q hq)
      · intro q hq
        exact ⟨[], rfl, checked.1.2 q hq⟩)
    (by
      intro v s a t h step
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at step
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil]
      constructor
      · intro q hq
        exact h.1 _ (stateBits_spec.mp (step.1 q hq))
      · intro q hq
        have choice : ∃ b, A.step q (pushBit a b) ∈ s.2 := by
          rcases Bool.or_eq_true_iff.mp (step.2 q hq) with hf | ht
          · exact ⟨false, stateBits_spec.mp hf⟩
          · exact ⟨true, stateBits_spec.mp ht⟩
        obtain ⟨b, hb⟩ := choice
        obtain ⟨u, hu, he⟩ := h.2 _ hb
        exact ⟨pushBit a b :: u, by simp [hu], he⟩) w.reverse
  rw [List.reverse_reverse] at hs
  rcases Bool.or_eq_true_iff.mp ok with bad | good
  · have reject := hs.1 _ (List.contains_iff_mem.mp bad)
    exact False.elim (Bool.false_ne_true (reject.symm.trans hw))
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp good
    obtain ⟨u, hu, he⟩ := hs.2 _ (List.contains_iff_mem.mp hp)
    refine ⟨hidden n p ++ u, p.length, by simp [hidden_drop, hu], ?_⟩
    unfold accepts run
    rw [List.foldl_append]
    exact he

theorem Recognizes.projectSuffix {A : Machine (n+1) Nat} {P : Env (n+1) → Prop}
    (h : A.Recognizes P) (B : Machine n Nat)
    (up : Cover (n+1) (Nat × Nat)) (lo : Suffix n) (paths : List (List Bool))
    (hu : A.forward B up = true) (hl : A.suffix B lo paths = true) :
    B.Recognizes (fun v => ∃ x, P (extend x v)) := by
  intro w
  exact (Iff.intro (suffix_sound hl) (forward_sound hu)).trans (h.image_iff w)

end Machine

private def block (offsets members : Packed) (i : Nat) : List Nat :=
  let j := offsets.get i
  (List.range (offsets.get (i+1) - j)).map fun t => members.get (j+t)

def suffixCover (n size : Nat) (badOffsets badStates goodOffsets goodStates edges : Packed) :
    Machine.Suffix n :=
  ⟨size, fun i => (block badOffsets badStates i, block goodOffsets goodStates i), edges.step n⟩

end WalnutLean
