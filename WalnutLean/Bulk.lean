import WalnutLean.Machine

/-!
# Certifying a whole transition column using bit sets

A unary digit transition can be any function from row numbers to row
numbers. Its certificate gives a list of masked shifts computing the
preimage of a set under that function. To verify *every* lookup at once,
test the whole domain and the binary digits of the row numbers. The
proof then applies to all subsets, including sets not known in advance.
-/

namespace WalnutLean.Bulk

/-- Ones at positions 0 through n-1. -/
def full (n : Nat) := (1 <<< n) - 1

@[simp] theorem full_bit (n i : Nat) : (full n).testBit i = decide (i < n) := by
  rw [full, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

/-- One operation, acting independently at all the masked positions.
    For a copy from below, the mask is written at the source positions.
    This convention makes a negative row number impossible. -/
inductive Move
  | fromBelow (distance mask : Nat)
  | fromAbove (distance mask : Nat)
  | exchange (distance mask : Nat)

def Move.pick : Move → Nat → Nat
  | .fromBelow d m, i => if (m <<< d).testBit i then i-d else i
  | .fromAbove d m, i => if m.testBit i then d+i else i
  | .exchange d m, i => if (m <<< d).testBit i then i-d
      else if m.testBit i then d+i else i

def Move.apply : Move → Nat → Nat
  | .fromBelow d m, x => x ^^^ ((x ^^^ (x <<< d)) &&& (m <<< d))
  | .fromAbove d m, x => x ^^^ ((x ^^^ (x >>> d)) &&& m)
  | .exchange d m, x =>
    -- When a mask specifies overlapping pairs, the upper endpoint takes
    -- priority. Even a malformed switch pattern still defines a function.
    let y := x ^^^ ((x ^^^ (x >>> d)) &&& m)
    y ^^^ ((y ^^^ (x <<< d)) &&& (m <<< d))

theorem Move.bit (op : Move) (x i : Nat) :
    (op.apply x).testBit i = x.testBit (op.pick i) := by
  cases op with
  | fromBelow d m =>
    simp only [apply, pick, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases decide (i ≥ d) <;> cases m.testBit (i-d) <;> simp
  | fromAbove d m =>
    simp only [apply, pick, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
    cases m.testBit i <;> simp
  | exchange d m =>
    simp only [apply, pick, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]
    cases decide (i ≥ d) <;> cases m.testBit (i-d) <;> cases m.testBit i <;> simp

abbrev Route := List Move

def route (p : Route) (i : Nat) := p.foldl (fun j op => op.pick j) i

def pull (p : Route) (x : Nat) := p.foldr Move.apply x

theorem pull_bit (p : Route) (x i : Nat) :
    (pull p x).testBit i = x.testBit (route p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons op p ih =>
    change (op.apply (pull p x)).testBit i = x.testBit (route p (op.pick i))
    rw [Move.bit, ih]

/-- A table stored one bit position at a time, high bit first.
    Bit i of each plane supplies one digit of the integer at row i. -/
def read : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => (if x.testBit i then 2^xs.length else 0) + read xs i

theorem read_map (xs : List Nat) (f : Nat → Nat) (i j : Nat)
    (h : ∀ x, (f x).testBit i = x.testBit j) :
    read (xs.map f) i = read xs j := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, read, List.length_map, h, ih]

/-- The identity table on 2^k rows. The new high bit is 0 on the old
    half and 1 on the new half. All other bit planes are duplicated. -/
def keys : Nat → List Nat
  | 0 => []
  | k+1 =>
    let n := 1 <<< k
    (full n <<< n) :: (keys k).map (fun x => (x &&& full n) ||| (x <<< n))

theorem keys_length (k : Nat) : (keys k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [keys, ih]

theorem identity (k i : Nat) (h : i < 2^k) : read (keys k) i = i := by
  induction k generalizing i with
  | zero => simp at h; exact h.symm
  | succ k ih =>
    rw [Nat.pow_succ] at h
    simp only [keys, Nat.one_shiftLeft, read, Nat.testBit_shiftLeft,
      full_bit, List.length_map, keys_length]
    by_cases e : i < 2^k
    · rw [read_map _ _ i i (by intro x; simp [Nat.testBit_shiftLeft, e, Nat.not_le.mpr e]),
          ih _ e]
      simp [Nat.not_le.mpr e]
    · have hi : i-2^k < 2^k := by omega
      rw [read_map _ _ i (i-2^k) (by intro x; simp [Nat.testBit_shiftLeft, e, Nat.le_of_not_gt e]),
          ih _ hi]
      simp [Nat.le_of_not_gt e, hi]

def preimage (n : Nat) (p : Route) (x : Nat) := pull p x &&& full n

theorem preimage_bit {n i : Nat} (h : i < n) (p : Route) (x : Nat) :
    (preimage n p x).testBit i = x.testBit (route p i) := by
  simp [preimage, pull_bit, h]

def check (n : Nat) (p : Route) (column : List Nat) : Bool :=
  Nat.ble n (1 <<< column.length) &&
  (preimage n p (full n) == full n) &&
  ((keys column.length).map (preimage n p) == column)

theorem sound {n : Nat} {p : Route} {column : List Nat} (ok : check n p column = true)
    {i : Nat} (hi : i < n) : read column i = route p i ∧ route p i < n := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      Nat.one_shiftLeft] at ok
  have lt : route p i < n := by
    have h := preimage_bit hi p (full n)
    rw [ok.1.2, full_bit, full_bit, decide_eq_true hi] at h
    exact of_decide_eq_true h.symm
  refine ⟨?_, lt⟩
  calc
    read column i = read ((keys column.length).map (preimage n p)) i := congrArg (read · i) ok.2.symm
    _ = read (keys column.length) (route p i) := read_map _ _ _ _ (preimage_bit hi p)
    _ = route p i := identity _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_ble_eq_true ok.1.1))

theorem lookup {n : Nat} {p : Route} {column : List Nat} (ok : check n p column = true)
    {i : Nat} (hi : i < n) (x : Nat) :
    (preimage n p x).testBit i = x.testBit (read column i) := by
  rw [preimage_bit hi, (sound ok hi).1]

structure Data where
  size : Nat
  zero : List Nat
  one : List Nat
  final : Nat

def Data.machine (d : Data) : Machine 1 Nat where
  start := 0
  step i a := if digit a 0 = 0 then read d.zero i else read d.one i
  accept := d.final.testBit

variable {d : Data} {p q : Route}

theorem bounded (pos : 0 < d.size) (h₀ : check d.size p d.zero = true)
    (h₁ : check d.size q d.one = true) (w : Word 1) : d.machine.run w < d.size := by
  induction w using snocInduction with
  | nil => exact pos
  | snoc w a ih =>
    rw [Machine.run_snoc]
    change (if digit a 0 = 0 then read d.zero _ else read d.one _) < _
    split
    · exact (sound h₀ ih).1.symm ▸ (sound h₀ ih).2
    · exact (sound h₁ ih).1.symm ▸ (sound h₁ ih).2

end WalnutLean.Bulk
