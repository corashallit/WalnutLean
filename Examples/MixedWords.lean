import WalnutLean.Sequence
import WalnutLean.Tables

/-!
# Changing the word used to compare the next letters

The Waterloo example files use one word for the equal blocks and,
occasionally, a different one for the last comparison. Keep both
arguments explicit. For binary next-letter words we can tell when a
replacement preserves *every* rt2 and minrt2 answer just by looking at
adjacent letters.
-/

namespace Examples.MixedWords

open WalnutLean
abbrev Letters := Nat → Nat

def same (w : Letters) (r s p : Nat) : Prop :=
  ∀ k, k < p → w (r+k) = w (s+k)

def inside (i n r m : Nat) := i ≤ r ∧ r + m ≤ i + n

def rt2 (w x : Letters) (i n p : Nat) : Prop :=
  ∃ r s, inside i n r (p+1) ∧ inside i n s (p+1) ∧
    same w r s p ∧ x (s+p) ≠ x (r+p)

def minrt2 (w x : Letters) (i n p : Nat) : Prop :=
  ¬rt2 w x i n p ∧ ∀ c, ¬rt2 w x i n c → c ≥ p

def pal (w : Letters) (r m : Nat) : Prop :=
  ∀ k, k < m → w (r+k) = w (r+m-1-k)

def unbal2 (w x : Letters) (i n : Nat) : Prop :=
  ∃ m r s, 2 ≤ m ∧ inside i n r m ∧ inside i n s m ∧
    pal w r m ∧ pal w s m ∧ same w (r+1) (s+1) (m-2) ∧ x r ≠ x s

theorem adjacent (w x : Letters) (i : Nat) :
    rt2 w x i 2 0 ↔ x i ≠ x (i+1) := by
  constructor
  · rintro ⟨r, s, ⟨_, _⟩, ⟨_, _⟩, _, h⟩ he
    have hr : r = i ∨ r = i+1 := by omega
    have hs : s = i ∨ s = i+1 := by omega
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [he] at h
  · intro h
    exact ⟨i+1, i, by unfold inside; omega, by unfold inside; omega,
      fun _ hk => by omega, h⟩

/-- In a binary word, the first letter and the places where it changes
    determine all letters. A global exchange of 0 and 1 is invisible. -/
theorem letters_of_adjacent {x y : Letters} (hx : ∀ i, x i < 2) (hy : ∀ i, y i < 2)
    (h : ∀ i, x i = x (i+1) ↔ y i = y (i+1)) :
    (∀ i, x i = y i) ∨ (∀ i, x i + y i = 1) := by
  have eq (i : Nat) : x i = y i ↔ x 0 = y 0 := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have := h i
      have := hx i
      have := hx (i+1)
      have := hy i
      have := hy (i+1)
      omega
  by_cases e : x 0 = y 0
  · exact .inl fun i => (eq i).mpr e
  · right
    intro i
    have := hx i
    have := hy i
    have := mt (eq i).mp e
    omega

theorem safe_rt2 {x y : Letters} (w : Letters) (hx : ∀ i, x i < 2) (hy : ∀ i, y i < 2) :
    (∀ i n p, rt2 w x i n p ↔ rt2 w y i n p) ↔
      (∀ i, x i = y i) ∨ (∀ i, x i + y i = 1) := by
  constructor
  · intro h
    apply letters_of_adjacent hx hy
    intro i
    simpa [adjacent] using not_congr (h i 2 0)
  · intro e
    have ne (r s : Nat) : x r ≠ x s ↔ y r ≠ y s := by
      rcases e with h | h
      · rw [h, h]
      · have := h r
        have := h s
        omega
    simp only [rt2, ne, implies_true]

theorem safe_minrt2 {x y : Letters} (w : Letters) (hx : ∀ i, x i < 2) (hy : ∀ i, y i < 2) :
    (∀ i n p, minrt2 w x i n p ↔ minrt2 w y i n p) ↔
      (∀ i, x i = y i) ∨ (∀ i, x i + y i = 1) := by
  constructor
  · intro h
    apply letters_of_adjacent hx hy
    intro i
    simpa [minrt2, adjacent] using h i 2 0
  · intro e
    have h := (safe_rt2 w hx hy).mpr e
    simp only [minrt2, h, implies_true]

/-- All three letters of the block word agree. The label word may
    still separate the two length-two palindromes in this window. -/
theorem three (w x : Letters) (i : Nat) (h : w i = w (i+1)) (h' : w (i+1) = w (i+2)) :
    unbal2 w x i 3 ↔ x i ≠ x (i+1) := by
  constructor
  · rintro ⟨m, r, s, _, ⟨_, _⟩, ⟨_, _⟩, _, _, _, bad⟩ e
    have hr : r = i ∨ r = i+1 := by omega
    have hs : s = i ∨ s = i+1 := by omega
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [e] at bad
  · intro e
    have two (r : Nat) (hr : w r = w (r+1)) : pal w r 2 := by
      intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [hr]
    exact ⟨2, i, i+1, by decide, by unfold inside; omega, by unfold inside; omega,
      two i h, two _ h', fun _ hk => by omega, e⟩

theorem change (w x : Letters) (i : Nat) (h : w i = w (i+1)) (h' : w (i+1) = w (i+2))
    (e : x i ≠ x (i+1)) (e' : x (i+1) ≠ x (i+2)) :
    minrt2 w x i 3 2 ∧ minrt2 w w i 3 0 ∧ rt2 w x i 3 1 ∧ ¬rt2 w w i 3 1 := by
  have yes : rt2 w x i 3 1 := by
    refine ⟨i+1, i, by unfold inside; omega, by unfold inside; omega, ?_, e'⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    exact h.symm
  have no (p : Nat) : ¬rt2 w w i 3 p := by
    rintro ⟨r, s, ⟨_, _⟩, ⟨_, _⟩, _, bad⟩
    have within (j : Nat) (hj : i ≤ j) (hj' : j < i+3) : w j = w i := by
      rcases (show j = i ∨ j = i+1 ∨ j = i+2 by omega) with rfl | rfl | rfl <;> simp [h, h']
    exact bad ((within _ (by omega) (by omega)).trans (within _ (by omega) (by omega)).symm)
  refine ⟨⟨?_, ?_⟩, ⟨no 0, fun _ _ => Nat.zero_le _⟩, yes, no 1⟩
  · rintro ⟨r, s, ⟨_, _⟩, ⟨_, _⟩, _, bad⟩
    exact bad (congrArg x (by omega))
  · intro c hc
    by_cases lt : c < 2
    · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact (hc ⟨i+1, i, by unfold inside; omega, by unfold inside; omega,
          fun _ hk => by omega, e⟩).elim
      · exact (hc yes).elim
    · omega

-- PD.txt and P.txt linked from the examples, and the built-in T.txt.
def PD : Binary := ⟨0, fun q b => Packed.get ⟨1, 0x2⟩ (2*q+b), Packed.get ⟨1, 0x1⟩⟩
def T : Binary := ⟨0, fun q b => Packed.get ⟨1, 0x6⟩ (2*q+b), Packed.get ⟨1, 0x2⟩⟩
def P : Binary := ⟨0, fun q b => Packed.get ⟨2, 0x7b84⟩ (2*q+b), Packed.get ⟨1, 0xc⟩⟩

theorem periodDoubling :
    minrt2 PD.get T.get 2 3 2 ∧ minrt2 PD.get PD.get 2 3 0 ∧
    rt2 PD.get T.get 2 3 1 ∧ ¬rt2 PD.get PD.get 2 3 1 :=
  change _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem balance :
    (unbal2 PD.get T.get 2 3 ∧ ¬unbal2 PD.get PD.get 2 3) ∧
    (unbal2 P.get T.get 0 3 ∧ ¬unbal2 P.get P.get 0 3) := by
  rw [three PD.get T.get 2 (by decide +kernel) (by decide +kernel),
      three PD.get PD.get 2 (by decide +kernel) (by decide +kernel),
      three P.get T.get 0 (by decide +kernel) (by decide +kernel),
      three P.get P.get 0 (by decide +kernel) (by decide +kernel)]
  decide +kernel

end Examples.MixedWords
