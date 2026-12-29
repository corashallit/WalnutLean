import WalnutLean.Pair

/-!
# Reading the nine states of the H8 answer

The high bits of the start, through the first 1 of the period, describe k.
The remaining bits of the period must be 0. The remaining bits of the
start must spell 01⁺0. The first four states remember the parity of the
prefix and the corresponding paperfolding sign.
-/

namespace Examples.Locations

open WalnutLean

/-- Regular paperfolding signs, starting at index zero. True means +1. -/
def fold (k : Nat) : Bool :=
  if h : k % 2 = 0 then !low (k/2) else fold (k/2)
termination_by k
decreasing_by omega

theorem fold_even (k : Nat) : fold (2*k) = !low k := by
  rw [fold, dif_pos (by omega), show 2*k/2 = k by omega]

theorem fold_odd (k : Nat) : fold (2*k+1) = fold k := by
  rw [fold, dif_neg (by omega), show (2*k+1)/2 = k by omega]

theorem fold_zero : fold 0 = true := by rw [fold]; rfl

def Good (k : Nat) : Prop := fold k = fold (k+1)

theorem good_zero : Good 0 := (fold_odd 0).symm

private theorem low_succ (i : Nat) : low (i+1) = !low i := by
  unfold low
  by_cases h : i%2 = 1 <;> simp [h] <;> omega

private theorem fold_append (k : Nat) (a : Bool) :
    fold (2*k + a.toNat) = (if a then fold k else !low k) := by
  cases a
  · exact fold_even k
  · exact fold_odd k

private theorem good_append (k : Nat) (a : Bool) :
    Good (2*k + a.toNat) ↔ a = (low k == fold k) := by
  unfold Good
  cases a
  · change fold (2*k) = fold (2*k+1) ↔ _
    rw [fold_even, fold_odd]
    cases low k <;> cases fold k <;> decide
  · change fold (2*k+1) = fold (2*k+1+1) ↔ _
    rw [fold_odd, show 2*k+1+1 = 2*(k+1) by omega, fold_even, low_succ]
    cases low k <;> cases fold k <;> decide

/-- A readable relabelling of the totalized answer automaton. -/
inductive State
  | head (odd up : Bool)
  | one | two | body | hit | dead
  deriving DecidableEq, Repr

open State

def step : State → Bool → Bool → State
  | .head odd up, a, false => .head a (if a then up else !odd)
  | .head odd up, a, true => if a = (odd == up) then .one else .dead
  | .one, false, false => .two
  | .two, true, false => .body
  | .body, true, false => .body
  | .body, false, false => .hit
  | _, _, _ => .dead

def locator : Machine 2 State where
  start := .head false true
  step s c := step s (c.val.testBit 0) (c.val.testBit 1)
  accept s := s == .hit

theorem padded : locator.step locator.start (blank _) = locator.start := rfl

abbrev read (i p : Nat) := locator.pairState i p

private theorem append (i p : Nat) (a b : Bool) :
    read (2*i + a.toNat) (2*p + b.toNat) = step (read i p) a b := by
  unfold read
  rw [Machine.pair_append padded]
  cases a <;> cases b <;> rfl

private theorem halve (i p : Nat) :
    read i p = step (read (i/2) (p/2)) (low i) (low p) := by
  simpa only [low_split] using append (i/2) (p/2) (low i) (low p)

/-- The run is in the body just before the final digit pair 00. -/
def span (r : Nat) := 2^(r+2)
def center (k r : Nat) := k * span r + 2^(r+1)

theorem span_succ (r : Nat) : span (r+1) = 2 * span r := by
  unfold span
  rw [Nat.pow_succ, Nat.mul_comm]

theorem center_succ (k r : Nat) : center k (r+1) = 2 * center k r := by
  unfold center
  rw [span_succ, Nat.mul_left_comm k 2, Nat.mul_add, Nat.pow_succ _ (r+1)]
  omega

/-- The exact arithmetic meaning of acceptance. -/
def Hit (i p : Nat) : Prop :=
  ∃ k r, Good k ∧ p = span (r+1) ∧ i + 2 = center k (r+1)

private def Inv : State → Nat → Nat → Prop
  | .head odd up, i, p => p = 0 ∧ odd = low i ∧ up = fold i
  | .one, i, p => p = 1 ∧ Good i
  | .two, i, p => p = 2 ∧ ∃ k, Good k ∧ i = 2*k
  | .body, i, p => ∃ k r, Good k ∧ p = span r ∧ i + 1 = center k r
  | .hit, i, p => Hit i p
  | .dead, _, _ => True

private theorem advance {s : State} {i p : Nat} (h : Inv s i p) (a b : Bool) :
    Inv (step s a b) (2*i+a.toNat) (2*p+b.toNat) := by
  cases s with
  | head odd up =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases b
    · exact ⟨rfl, (low_append i a).symm, (fold_append i a).symm⟩
    · rw [step]
      split
      · exact ⟨rfl, (good_append i a).mpr (by assumption)⟩
      · trivial
  | one =>
    obtain ⟨rfl, hi⟩ := h
    cases a <;> cases b <;> first | exact ⟨rfl, i, hi, rfl⟩ | trivial
  | two =>
    obtain ⟨rfl, k, hk, rfl⟩ := h
    cases a <;> cases b <;> try trivial
    exact ⟨k, 0, hk, rfl, by change 2*(2*k)+1+1 = k*4+2; omega⟩
  | body =>
    obtain ⟨k, r, hk, rfl, hi⟩ := h
    cases a <;> cases b <;> try trivial
    · exact ⟨k, r, hk, (span_succ r).symm, by rw [center_succ]; simp; omega⟩
    · exact ⟨k, r+1, hk, (span_succ r).symm, by rw [center_succ]; simp; omega⟩
  | hit | dead => cases a <;> cases b <;> trivial

private theorem invariant (i p : Nat) : Inv (read i p) i p := by
  by_cases hz : i = 0 ∧ p = 0
  · obtain ⟨rfl, rfl⟩ := hz
    unfold read
    rw [Machine.pair_zero]
    exact ⟨rfl, rfl, fold_zero.symm⟩
  rw [halve]
  have t := advance (invariant (i/2) (p/2)) (low i) (low p)
  rwa [low_split, low_split] at t
termination_by i+p
decreasing_by omega

private theorem head_read (i : Nat) : read i 0 = .head (low i) (fold i) := by
  by_cases hi : i = 0
  · subst i
    rw [fold_zero]
    exact Machine.pair_zero locator
  have h := append (i/2) 0 (low i) false
  rw [low_split, head_read (i/2), step] at h
  have t := fold_append (i/2) (low i)
  rw [low_split] at t
  rw [t]
  exact h
termination_by i
decreasing_by omega

private theorem one_read {k : Nat} (hk : Good k) : read k 1 = .one := by
  have h := append (k/2) 0 (low k) true
  have ht := good_append (k/2) (low k)
  rw [low_split] at ht
  rw [low_split, head_read, step, if_pos (ht.mp hk)] at h
  exact h

theorem center_pos (k r : Nat) : 0 < center k r := by
  have : 0 < 2^(r+1) := Nat.two_pow_pos _
  unfold center
  omega

private theorem body_read {k : Nat} (hk : Good k) (r : Nat) :
    read (center k r - 1) (span r) = .body := by
  induction r with
  | zero =>
    have a : read (2*k) 2 = .two := by
      have e := append k 1 false false
      rw [one_read hk] at e
      exact e
    have b := append (2*k) 2 true false
    rw [a] at b
    rw [show center k 0 - 1 = 2*(2*k)+1 by change k*4+2-1 = _; omega]
    exact b
  | succ r ih =>
    have h := append (center k r - 1) (span r) true false
    rw [ih] at h
    rw [center_succ, span_succ,
        show 2*center k r - 1 = 2*(center k r-1)+1 by have := center_pos k r; omega]
    exact h

theorem read_iff (i p : Nat) : locator.accept (read i p) = true ↔ Hit i p := by
  constructor
  · intro h
    have he : read i p = .hit := by
      cases e : read i p <;> rw [e] at h <;> first | rfl | contradiction
    have t := invariant i p
    rw [he] at t
    exact t
  · rintro ⟨k, r, hk, rfl, hi⟩
    have t := append (center k r - 1) (span r) false false
    rw [body_read hk] at t
    rw [center_succ] at hi
    rw [span_succ, show i = 2*(center k r-1) by omega]
    exact congrArg locator.accept t

theorem hit_iff (i p : Nat) :
    Hit i p ↔ ∃ k r, Good k ∧ p = 2^(r+3) ∧ i = k*p + p/2 - 2 := by
  have eq (r : Nat) : span (r+1) / 2 = 2^(r+1+1) := by
    unfold span
    rw [Nat.pow_succ _ (r+1+1)]
    omega
  constructor
  · rintro ⟨k, r, hk, rfl, hi⟩
    refine ⟨k, r, hk, rfl, ?_⟩
    unfold center at hi
    rw [eq]
    omega
  · rintro ⟨k, r, hk, hp, hi⟩
    change p = span (r+1) at hp
    subst p
    refine ⟨k, r, hk, rfl, ?_⟩
    rw [hi, eq]
    have h := center_pos k r
    rw [← show center k (r+1) = k * span (r+1) + 2^(r+1+1) from rfl, center_succ]
    omega

end Examples.Locations
