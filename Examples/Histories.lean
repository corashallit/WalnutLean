import Examples.StateBound

/-!
# Packing mutually incompatible Thue–Morse histories

Read a history newest answer first. Compatibility means that in every
two adjacent positions the histories have a yes in common. Build a family
in which no two distinct histories are compatible. The two constructors
prepend no-yes and yes-no-yes, respectively.
-/

namespace Examples.Histories

open Examples.StateBound

def Compatible (n x y : Nat) : Prop :=
  ∀ i, i+1 < n → (P i x ∧ P i y) ∨ (P (i+1) x ∧ P (i+1) y)

private def numbers : Nat → Nat × Nat × Nat
  | 0 => (1, 1, 2)
  | n+1 => let t := numbers n; (t.2.1, t.2.2, t.1 + t.2.1)

/-- The number of maximal independent sets of a path on n vertices. -/
def M (n : Nat) := (numbers n).1

theorem next (n : Nat) : M (n+3) = M n + M (n+1) := rfl

theorem increasing (n : Nat) : M n ≤ M (n+1) := by
  match n with
  | 0 => exact Nat.le_refl 1
  | 1 => exact Nat.le_succ 1
  | 2 => exact Nat.le_refl 2
  | n+3 =>
    rw [next n, show n+3+1 = n+1+3 by omega, next (n+1)]
    exact Nat.add_le_add (increasing n) (increasing (n+1))
termination_by n

/-- In particular the node lower bound doubles at least every three steps. -/
theorem exponential (k : Nat) : 2^k ≤ M (3*k) := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, show 3*(k+1) = 3*k+3 by omega, next]
    have := increasing (3*k)
    omega

theorem split_count (n : Nat) : M (n+2) = M n + M (n-1) := by
  cases n with
  | zero => rfl
  | succ n => exact (next n).trans (Nat.add_comm _ _)

private def a (x : Nat) := 4*x+1
private def b (x : Nat) := 2*(4*x+1)

def pack : Nat → Nat → Nat
  | 0, _ => 0
  | 1, _ => 1
  | n+2, i =>
    if i < M n then a (pack n i)
    else b (pack (n-1) (i-M n))
termination_by n _ => n

private theorem sa (k x : Nat) : P (k+2) (a x) ↔ P k x := two_steps k x
private theorem sb (k x : Nat) : P (k+3) (b x) ↔ P k x := (even_step _ _).trans (two_steps k x)

private theorem ab (n x y : Nat) : ¬ Compatible (n+2) (a x) (b y) := by
  intro h
  rcases h 0 (by omega) with h | h
  · exact no x h.1
  · exact no y ((even_step 0 _).mp h.2)

theorem separate (n i j : Nat) (hi : i < M n) (hj : j < M n)
    (c : Compatible n (pack n i) (pack n j)) : i = j := by
  match n with
  | 0 | 1 =>
    change i < 1 at hi
    change j < 1 at hj
    omega
  | n+2 =>
    rw [split_count] at hi hj
    by_cases u : i < M n <;> by_cases v : j < M n <;>
      simp only [pack, u, v, if_true, if_false] at c
    · apply separate n i j u v
      intro k hk
      have h := c (k+2) (by omega)
      rw [sa, sa, show k+2+1 = (k+1)+2 by omega, sa, sa] at h
      exact h
    · exact (ab _ _ _ c).elim
    · exact (ab n _ _ (fun k hk => (c k hk).imp And.symm And.symm)).elim
    · have e := separate (n-1) (i-M n) (j-M n) (by omega) (by omega) (by
        intro k hk
        have h := c (k+3) (by omega)
        rw [sb, sb, show k+3+1 = (k+1)+3 by omega, sb, sb] at h
        exact h)
      omega
termination_by n

/-- Compatibility of the tails, plus agreement at their first position,
    implies compatibility of the full histories. -/
theorem extend (n x y : Nat) (c : Compatible n (x/2) (y/2))
    (agree : P 0 (x/2) ↔ P 0 (y/2)) : Compatible (n+1) x y := by
  intro i hi
  cases i with
  | zero =>
    by_cases h : P 0 (x/2)
    · exact .inr ⟨(half 0 x).mpr h, (half 0 y).mpr (agree.mp h)⟩
    · left
      constructor
      · exact Classical.byContradiction fun bad => h ((half 0 x).mp (after_no x bad))
      · exact Classical.byContradiction fun bad =>
          h (agree.mpr ((half 0 y).mp (after_no y bad)))
  | succ i =>
    rw [half i, half i, half (i+1), half (i+1)]
    exact c i (by omega)

/-- Throw away the newest bit of each packed history. A merge respecting
    both observations can only identify identical indices. -/
theorem inject (n i j : Nat) (hi : i < M (n+1)) (hj : j < M (n+1))
    (c : Compatible n (pack (n+1) i / 2) (pack (n+1) j / 2))
    (agree : P 0 (pack (n+1) i / 2) ↔ P 0 (pack (n+1) j / 2)) : i = j :=
  separate _ _ _ hi hj (extend _ _ _ c agree)

private instance (k x : Nat) : Decidable (P k x) := by unfold P; infer_instance

/-- Choose a packed history with a subset of the original yes answers. -/
def pick : Nat → Nat → Nat
  | 0, _ | 1, _ => 0
  | n+2, x =>
    if P 1 x then pick n (x/2/2)
    else M n + pick (n-1) (x/2/2/2)
termination_by n _ => n

theorem cover (n x : Nat) :
    pick n x < M n ∧ ∀ k, k < n → P k (pack n (pick n x)) → P k x := by
  match n with
  | 0 => rw [pick]; exact ⟨Nat.zero_lt_one, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | 1 =>
    rw [pick]
    refine ⟨Nat.zero_lt_one, ?_⟩
    intro k hk h
    have e : k = 0 := by omega
    subst k
    rw [pack] at h
    exact (no 0 h).elim
  | n+2 =>
    rw [pick, split_count]
    split
    · rename_i h
      obtain ⟨lt, c⟩ := cover n (x/2/2)
      refine ⟨by omega, ?_⟩
      rw [pack, if_pos lt]
      intro k hk p
      match k with
      | 0 => exact (no _ p).elim
      | 1 => exact h
      | k+2 =>
        rw [half (k+1) x, half k (x/2)]
        exact c k (by omega) ((sa _ _).mp p)
    · rename_i h
      obtain ⟨lt, c⟩ := cover (n-1) (x/2/2/2)
      refine ⟨by omega, ?_⟩
      rw [pack, if_neg (by omega), Nat.add_sub_cancel_left]
      intro k hk p
      match k with
      | 0 => exact Classical.byContradiction fun e => h (after_no x e)
      | 1 => exact (no _ ((even_step 0 _).mp p)).elim
      | 2 =>
        rw [half 1 x]
        exact after_no _ (fun e => h ((half 0 x).mpr e))
      | k+3 =>
        rw [half (k+2) x, half (k+1) (x/2), half k (x/2/2)]
        exact c k (by omega) ((sb _ _).mp p)
termination_by n

def history (r i : Nat) := pack (r+3) i / 2

def select (r x : Nat) := pick (r+3) (2*x+1)

theorem select_spec (r x : Nat) :
    select r x < M (r+3) ∧
    (P 0 (history r (select r x)) ↔ P 0 x) ∧
    ∀ k, k < r+2 → P k (history r (select r x)) → P k x := by
  obtain ⟨lt, c⟩ := cover (r+3) (2*x+1)
  have sub (k : Nat) (hk : k < r+2) (h : P k (history r (select r x))) : P k x :=
    (odd_step k x).mp (c (k+1) (by omega) ((half k _).mpr h))
  refine ⟨lt, ⟨sub 0 (by omega), ?_⟩, sub⟩
  intro h
  apply Classical.byContradiction
  intro hn
  have p : P 0 (pack (r+3) (select r x)) := Classical.byContradiction fun e =>
    hn ((half 0 _).mp (after_no _ e))
  exact (odd_zero x).mp (c 0 (by omega) p) h

theorem start (r : Nat) : P 0 (history r 0) := by
  have pos (k : Nat) : 0 < M k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.lt_of_lt_of_le ih (increasing k)
  rw [history, pack, if_pos (pos _), a]
  rw [show (4*pack (r+1) 0+1)/2 = 2*pack (r+1) 0 by omega]
  exact yes _

end Examples.Histories
