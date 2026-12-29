import WalnutLean.Bulk
import WalnutLean.Tables

/-!
# Checking a determinization on binary words

A row of an NFA may have no edge, one edge or many edges with the
same label. Column k holds the kth such edge for every row that has
one. Only the domain mask and target table define the relation.
The routes and the graph of suffixes are separate proof data.
-/

namespace WalnutLean

open Bulk

structure Column where
  domain : Nat
  target : List Nat

structure NFA where
  size : Nat
  start : Nat
  zero : List Column
  one : List Column
  final : Nat

namespace NFA

def columns (A : NFA) (a : Col 1) := if digit a 0 = 0 then A.zero else A.one

def edge (A : NFA) (i : Nat) (a : Col 1) (j : Nat) : Prop :=
  ∃ c ∈ A.columns a, c.domain.testBit i = true ∧ read c.target i = j

def finishes (A : NFA) (i : Nat) : Word 1 → Prop
  | [] => A.final.testBit i = true
  | a :: w => ∃ j, A.edge i a j ∧ A.finishes j w

def accepts (A : NFA) (w : Word 1) := A.finishes A.start w

/-- Equal sets of successful starting states imply indistinguishability
    in every left context, even when the prefix has many possible runs. -/
theorem left_context {A : NFA} {x y : Word 1}
    (h : ∀ i, A.finishes i x ↔ A.finishes i y) (u : Word 1) (i : Nat) :
    A.finishes i (u ++ x) ↔ A.finishes i (u ++ y) := by
  induction u generalizing i with
  | nil => exact h i
  | cons a u ih => simp only [List.cons_append, finishes, ih]

/-- When an answer state is reachable, the source set determines
    its acceptance bit. The converse can fail. -/
theorem answer_bit {A : NFA} {Q : Type} {D : Machine 1 Q}
    (eq : ∀ w, A.accepts w ↔ D.accepts w) {x y : Word 1}
    (h : ∀ i, A.finishes i x ↔ A.finishes i y) (u : Word 1) :
    D.accept (x.foldl D.step (D.run u)) = D.accept (y.foldl D.step (D.run u)) := by
  have e := (eq (u ++ x)).symm.trans ((left_context h u A.start).trans (eq (u ++ y)))
  simp only [Machine.accepts, Machine.run, List.foldl_append] at e
  exact Bool.eq_iff_iff.mpr e

def valid (n : Nat) : List Column → List Route → Bool
  | [], [] => true
  | c :: cs, p :: ps => check n p c.target && valid n cs ps
  | _, _ => false

def back (n : Nat) (x : Nat) : List Column → List Route → Nat
  | c :: cs, p :: ps => (c.domain &&& preimage n p x) ||| back n x cs ps
  | _, _ => 0

private theorem back_spec {n i x : Nat} {cs : List Column} {ps : List Route}
    {P : Nat → Prop} (ok : valid n cs ps = true) (hi : i < n)
    (h : ∀ j, j < n → (x.testBit j = true ↔ P j)) :
    (back n x cs ps).testBit i = true ↔
      ∃ c ∈ cs, c.domain.testBit i = true ∧ P (read c.target i) := by
  induction cs generalizing ps with
  | nil => cases ps <;> simp [back]
  | cons c cs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [valid, Bool.and_eq_true] at ok
      have lt := (sound ok.1 hi).1.symm ▸ (sound ok.1 hi).2
      rw [back, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
          lookup ok.1 hi, h _ lt, ih ok.2]
      simp

structure Routes where
  zero : List Route
  one : List Route

def Routes.atDigit (r : Routes) (a : Col 1) :=
  if digit a 0 = 0 then r.zero else r.one

def applies (A : NFA) (r : Routes) :=
  Nat.ble A.start.succ A.size &&
  valid A.size A.zero r.zero && valid A.size A.one r.one

def update (A : NFA) (r : Routes) (d : Data) (p q : Route)
    (s : Nat × Nat) (a : Col 1) (t : Nat × Nat) :=
  (t.1 == back A.size s.1 (A.columns a) (r.atDigit a)) &&
  (t.2 == preimage d.size (if digit a 0 = 0 then p else q) s.2)

def certifies (A : NFA) (r : Routes) (d : Data) (p q : Route)
    (g : Cover 1 (Nat × Nat)) :=
  (g.label 0 == (A.final, d.final)) &&
  g.check (fun s => s.1.testBit A.start == s.2.testBit 0) (update A r d p q)

variable {A : NFA} {r : Routes} {d : Data} {p q : Route} {g : Cover 1 (Nat × Nat)}

/-- Simultaneous exact preimages on the NFA and the proposed DFA. -/
theorem equivalent (validA : A.applies r = true) (pos : 0 < d.size)
    (h₀ : check d.size p d.zero = true) (h₁ : check d.size q d.one = true)
    (ok : A.certifies r d p q g = true) (w : Word 1) :
    A.accepts w ↔ d.machine.accepts w := by
  rw [certifies, Bool.and_eq_true, beq_iff_eq] at ok
  rw [applies, Bool.and_eq_true, Bool.and_eq_true] at validA
  let claims (v : Word 1) (s : Nat × Nat) : Prop :=
    (∀ i, i < A.size → (s.1.testBit i = true ↔ A.finishes i v)) ∧
    (∀ j, j < d.size → s.2.testBit j = d.machine.accept (v.foldl d.machine.step j))
  obtain ⟨s, hs, good⟩ := Cover.induct ok.2 (fun u s => claims u.reverse s)
    (by rw [ok.1]; exact ⟨fun _ _ => Iff.rfl, fun _ _ => rfl⟩)
    (by
      intro v s a t h e
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rw [update, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at e
      constructor
      · intro i hi
        have hv : valid A.size (A.columns a) (r.atDigit a) = true := by
          unfold columns Routes.atDigit
          split
          · exact validA.1.2
          · exact validA.2
        rw [e.1, back_spec hv hi h.1, finishes]
        constructor
        · rintro ⟨c, hc, hd, hp⟩
          exact ⟨_, ⟨c, hc, hd, rfl⟩, hp⟩
        · rintro ⟨_, ⟨c, hc, hd, rfl⟩, hp⟩
          exact ⟨c, hc, hd, hp⟩
      · intro j hj
        rw [e.2, List.foldl_cons]
        change _ = d.machine.accept (v.reverse.foldl d.machine.step
          (if digit a 0 = 0 then read d.zero j else read d.one j))
        split
        · rw [preimage_bit hj, (sound h₀ hj).1]
          exact h.2 _ (sound h₀ hj).2
        · rw [preimage_bit hj, (sound h₁ hj).1]
          exact h.2 _ (sound h₁ hj).2) w.reverse
  rw [List.reverse_reverse] at hs
  rw [accepts, ← hs.1 _ (Nat.le_of_ble_eq_true validA.1.1), beq_iff_eq.mp good, hs.2 _ pos]
  rfl

/-- Check a finite collection of pairwise distinguishing suffixes. -/
def separates (D : Machine 1 Nat) (n : Nat) (prefixes : Nat → Word 1)
    (suffixes : List (Word 1)) : Bool :=
  every n fun i => every i fun j => suffixes.any fun v =>
    D.accept (D.run (prefixes i ++ v)) != D.accept (D.run (prefixes j ++ v))

theorem necessary {D : Machine 1 Nat} {n : Nat} {prefixes : Nat → Word 1}
    {suffixes : List (Word 1)} (eq : ∀ w, A.accepts w ↔ D.accepts w)
    (ok : separates D n prefixes suffixes = true) {Q : Type} {B : Machine 1 Q}
    (h : ∀ w, A.accepts w ↔ B.accepts w) :
    ∃ f : Fin n → Q, (∀ i j, f i = f j → i = j) ∧ ∀ i, ∃ w, B.run w = f i := by
  refine ⟨fun i => B.run (prefixes i.val), ?_, fun i => ⟨prefixes i, rfl⟩⟩
  have neq (i j : Fin n) (lt : j.val < i.val)
      (same : B.run (prefixes i) = B.run (prefixes j)) : False := by
    unfold separates at ok
    have diff := every_spec (every_spec ok i i.isLt) j lt
    rw [List.any_eq_true] at diff
    obtain ⟨v, _, hv⟩ := diff
    have e : B.accepts (prefixes i ++ v) ↔ B.accepts (prefixes j ++ v) := by
      simp only [Machine.accepts, Machine.run, List.foldl_append] at same ⊢
      rw [same]
    have bad := (eq _).symm.trans ((h _).trans (e.trans ((h _).symm.trans (eq _))))
    exact (bne_iff_ne.mp hv) (Bool.eq_iff_iff.mpr bad)
  intro i j same
  rcases Nat.lt_trichotomy i.val j.val with lt | e | lt
  · exact (neq j i lt same.symm).elim
  · exact Fin.ext e
  · exact (neq i j lt same).elim

end NFA
end WalnutLean
