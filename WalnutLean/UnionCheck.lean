import WalnutLean.UnionBasis
import WalnutLean.Bulk
import WalnutLean.Replay
import WalnutLean.Tables

/-!
# An executable check for union bases over an arbitrary finite alphabet

Give each state a row of bits, one per retained suffix. For every letter,
the union of its successors' rows must agree with the row computed from
the union equations. Concatenate the letters' rows to test the equation
for one state at a time.

Check the same equations on the input NFA and on a proposed deterministic
answer. Agreement on their initial rows then proves language equality.
-/

namespace WalnutLean.UnionBasis

/-- Finite lookup data used by the exporter. Even indices go left. -/
inductive Bank where
  | leaf (x : Nat)
  | split (evens odds : Bank)

def Bank.get : Bank → Nat → Nat
  | .leaf x, _ => x
  | .split l r, i => if i.testBit 0 then r.get (i >>> 1) else l.get (i >>> 1)

/-- At position a * r + i in row j, a one means the certificate uses
    set j in the preimage of set i under letter a. -/
structure Rule where
  size : Nat
  rows : List Nat

def mix : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, x => (if x.testBit 0 then m else 0) ||| mix ms (x >>> 1)

theorem mix_spec (ms : List Nat) (x k : Nat) :
    (mix ms x).testBit k = true ↔
      ∃ j, j < ms.length ∧ (ms[j]?.getD 0).testBit k = true ∧ x.testBit j = true := by
  induction ms generalizing x with
  | nil => simp [mix]
  | cons m ms ih =>
    rw [mix, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [Nat.testBit_shiftRight, Nat.add_comm 1, List.length_cons]
    constructor
    · rintro (h | ⟨j, hj, h, hx⟩)
      · split at h
        · exact ⟨0, Nat.zero_lt_succ _, h, by assumption⟩
        · simp at h
      · exact ⟨j+1, Nat.succ_lt_succ hj, h, hx⟩
    · rintro ⟨_ | j, hj, h, hx⟩
      · left
        rw [if_pos hx]
        exact h
      · exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, h, hx⟩

def block (r a x : Nat) := (x &&& Bulk.full r) <<< (a*r)

theorem block_spec {r i : Nat} (hi : i < r) (a b x : Nat) :
    (block r b x).testBit (a*r+i) = true ↔ b = a ∧ x.testBit i = true := by
  rcases Nat.lt_trichotomy b a with lt | eq | gt
  · have h := Nat.mul_le_mul_right r (show b+1 ≤ a from lt)
    rw [Nat.succ_mul] at h
    simp [block, Nat.testBit_shiftLeft, show b*r ≤ a*r+i by omega,
      show ¬(a*r+i-b*r < r) by omega, Nat.ne_of_lt lt]
  · subst b
    simp [block, Nat.testBit_shiftLeft, hi]
  · have h := Nat.mul_le_mul_right r (show a+1 ≤ b from gt)
    rw [Nat.succ_mul] at h
    simp [block, Nat.testBit_shiftLeft, show ¬(b*r ≤ a*r+i) by omega, Nat.ne_of_gt gt]

/-- A finite relation. The target is taken modulo size. -/
structure Rows where
  size : Nat
  start : Fin size
  final : Nat
  count : Nat → Nat
  letter : Nat → Nat → Nat
  dest : Nat → Nat → Nat

namespace Rows
variable (A : Rows)

def move (q i : Nat) : Fin A.size :=
  ⟨A.dest q i % A.size, Nat.mod_lt _ (Nat.zero_lt_of_lt A.start.isLt)⟩

def input (k : Nat) : Automaton (Fin k) (Fin A.size) where
  start := A.start
  edge q a t := ∃ j, j < A.count q ∧ A.letter q j = a.val ∧ A.move q j = t
  final q := A.final.testBit q = true

def unionRow (r : Nat) (L : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => block r (A.letter q j) (L (A.move q j)) ||| unionRow r L q j

theorem union_spec {r i : Nat} (hi : i < r) (L : Nat → Nat) (q a h : Nat) :
    (A.unionRow r L q h).testBit (a*r+i) = true ↔
      ∃ j, j < h ∧ A.letter q j = a ∧ (L (A.move q j)).testBit i = true := by
  induction h with
  | zero => simp [unionRow]
  | succ h ih =>
    rw [unionRow, Nat.testBit_or, Bool.or_eq_true, block_spec hi, ih]
    constructor
    · rintro (top | ⟨j, hj, e⟩)
      · exact ⟨h, Nat.lt_succ_self _, top⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
    · rintro ⟨j, hj, e⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
      · exact .inl e
      · exact .inr ⟨j, lt, e⟩

def test (R : Rule) (L : Nat → Nat) (q : Nat) :=
  ((L q).testBit 0 == A.final.testBit q) &&
  (A.unionRow R.size L q (A.count q) == mix R.rows (L q))

def basis (k : Nat) {R : Rule} {L : Nat → Nat} (pos : 0 < R.size)
    (len : R.rows.length = R.size) (ok : every A.size (A.test R L) = true) :
    Basis (A.input k) (Fin R.size) where
  root := ⟨0, pos⟩
  label i q := (L q).testBit i = true
  term i a j := (R.rows[j.val]?.getD 0).testBit (a.val*R.size+i.val) = true
  terminal := by
    funext q
    have e := every_spec ok q q.isLt
    rw [test, Bool.and_eq_true, beq_iff_eq] at e
    change ((L q).testBit 0 = true) = (A.final.testBit q = true)
    rw [e.1]
  decompose := by
    intro i a q
    have e := every_spec ok q q.isLt
    rw [test, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at e
    have iff := A.union_spec i.isLt L q a (A.count q)
    rw [e.2, mix_spec, len] at iff
    constructor
    · rintro ⟨_, ⟨j, hj, ha, rfl⟩, h⟩
      obtain ⟨t, ht, he⟩ := iff.mpr ⟨j, hj, ha, h⟩
      exact ⟨⟨t, ht⟩, he⟩
    · rintro ⟨t, ht⟩
      obtain ⟨j, hj, ha, h⟩ := iff.mp ⟨t.val, t.isLt, ht⟩
      exact ⟨_, ⟨j, hj, ha, rfl⟩, h⟩

end Rows

/-- One successor for each letter. The state numbering starts at zero. -/
structure Target where
  size : Nat
  pos : 0 < size
  final : Nat
  dest : Nat → Nat → Nat

namespace Target

variable (D : Target) {k : Nat}

def graph (k : Nat) : Rows :=
  ⟨D.size, ⟨0, D.pos⟩, D.final, fun _ => k, fun _ j => j, D.dest⟩

def move (i : Fin D.size) (a : Fin k) : Fin D.size := (D.graph k).move i a

def run (w : List (Fin k)) : Fin D.size := w.foldl D.move ⟨0, D.pos⟩

def accepts (w : List (Fin k)) : Prop := D.final.testBit (D.run w) = true

theorem graph_iff (w : List (Fin k)) :
    ((D.graph k).input k).accepts w ↔ D.accepts w := by
  suffices ∀ i : Fin D.size, ((D.graph k).input k).pre w ((D.graph k).input k).final i ↔
      D.final.testBit (w.foldl D.move i).val = true from this ⟨0, D.pos⟩
  intro i
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, ← ih]
    change (∃ t, ((D.graph k).input k).edge i a t ∧
       ((D.graph k).input k).pre w ((D.graph k).input k).final t) ↔ _
    constructor
    · rintro ⟨_, ⟨j, _, hj, rfl⟩, h⟩
      change j = a.val at hj
      subst j
      exact h
    · exact fun h => ⟨_, ⟨a.val, a.isLt, rfl, rfl⟩, h⟩

end Target

theorem equivalent {k : Nat} {R : Rule} {X Y : Nat → Nat} {A : Rows} {D : Target}
    (pos : 0 < R.size) (len : R.rows.length = R.size) (start : X A.start = Y 0)
    (ha : every A.size (A.test R X) = true)
    (hd : every D.size ((D.graph k).test R Y) = true) (w : List (Fin k)) :
    (A.input k).accepts w ↔ D.accepts w := by
  let first := A.basis k pos len ha
  let second := (D.graph k).basis k pos len hd
  have e : first.start = second.start := by
    funext i
    change ((X A.start).testBit i = true) = ((Y 0).testBit i = true)
    rw [start]
  rw [← first.correct, ← D.graph_iff, ← second.correct, Basis.run, Basis.run, e]
  rfl

end WalnutLean.UnionBasis
