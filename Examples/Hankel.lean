import Examples.HankelData
import Examples.Locations

/-!
# The periods and positions of extremal repetitions in H8

Proposition 6 of Cora Shallit and Jeffrey Shallit, arXiv:2612.10148,
asks for three bounds. A single open query also records *where* the
longest near-squares occur. See `locations` for the full classification.

    (p>=1) & ~Ex ((i<=x & (x+4<i+p | (p<6 & x<i+p))) & H8[x]!=H8[x+p])

For p from 1 through 5 we test squares. For p ≥ 6 we test length 2p−4.
See the separate bridge for the identification with the paper's definition.
-/

namespace Examples.Hankel

open WalnutLean Locations HankelData

def H8 : Nat → Nat := wordH8.get

/-- Starting index, length of the factor, period. All indices start at zero. -/
def Period (i len p : Nat) : Prop :=
  ∀ j, i ≤ j → j+p < i+len → H8 j = H8 (j+p)

private def Query (i p : Nat) : Prop :=
  1 ≤ p ∧ ¬ ∃ x, (i ≤ x ∧ ¬ (¬ (x+4 < i+p) ∧ ¬ (p < 6 ∧ x < i+p))) ∧
    ∃ y, y = x+p ∧ H8 x ≠ H8 y

/-- Match the human-readable state names to Walnut's numbering. -/
private def label : Nat → State
  | 0 => .head false true
  | 1 => .head true true
  | 2 => .one
  | 3 => .head false false
  | 4 => .two
  | 5 => .head true false
  | 6 => .body
  | 7 => .hit
  | _ => .dead

private theorem query_iff (i p : Nat) : Query i p ↔ Hit i p := by
  have h : locator.Recognizes (fun v => Query (v 0) (v 1)) :=
    m18_spec.transfer locator ⟨9, fun q => (q, label q), m18.step⟩ (by decide +kernel)
  exact (Machine.Recognizes.pair_iff (P := Query) h padded i p).symm.trans (read_iff i p)

private theorem period_iff (i p : Nat) (hp : 6 ≤ p) :
    Period i (2*p-4) p ↔ Hit i p := by
  rw [← query_iff]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨x, ⟨hx, hx'⟩, y, rfl, hne⟩
    exact hne (h x hx (by omega))
  · rintro ⟨_, h⟩ x hx hend
    apply Classical.byContradiction
    intro ne
    exact h ⟨x, ⟨hx, by omega⟩, x+p, rfl, ne⟩

/-- For p ≥ 6, the factors of length 2p−4 with period p occur precisely at
    the indicated scales and translates. The sign condition is independent
    of the scale. -/
theorem locations (i p : Nat) (hp : 6 ≤ p) :
    Period i (2*p-4) p ↔
      ∃ k r, fold k = fold (k+1) ∧ p = 2^(r+3) ∧ i = k*p + p/2 - 2 :=
  (period_iff i p hp).trans (hit_iff i p)

private theorem even_start {i p : Nat} (h : Hit i p) : i % 2 = 0 := by
  obtain ⟨k, r, _, _, hi⟩ := h
  rw [center_succ] at hi
  omega

/-- A longer run would give two consecutive extremal starting positions. -/
theorem upper (i p : Nat) (hp : 6 ≤ p) : ¬ Period i (2*p-3) p := by
  intro h
  have first := even_start ((period_iff i p hp).mp (fun j hj he => h j hj (by omega)))
  have second := even_start ((period_iff (i+1) p hp).mp
    (fun j hj he => h j (by omega) (by omega)))
  omega

theorem squarefree (i p : Nat) (hp : 1 ≤ p) : ¬ Period i (2*p) p := by
  intro h
  by_cases hbig : 6 ≤ p
  · exact upper i p hbig (fun j hj he => h j hj (by omega))
  have q : Query i p := by
    refine ⟨hp, ?_⟩
    rintro ⟨x, ⟨hx, hx'⟩, y, rfl, hne⟩
    exact hne (h x hx (by omega))
  obtain ⟨k, r, _, rfl, _⟩ := (query_iff i p).mp q
  unfold span at hbig
  have hpow := Nat.two_pow_pos r
  simp only [Nat.pow_succ] at hbig
  omega

/-- The bound is attained for every power of two at least eight. -/
theorem sharp (r : Nat) (hr : 8 ≤ 2^r) :
    Period (2^r/2-2) (2*2^r-4) (2^r) := by
  apply (locations _ _ (by omega)).mpr
  match r with
  | 0 | 1 | 2 => simp at hr
  | s+3 => exact ⟨0, s, good_zero, rfl, by rw [Nat.zero_mul, Nat.zero_add]⟩

theorem periods (p : Nat) (hp : 6 ≤ p) :
    (∃ i, Period i (2*p-4) p) ↔ ∃ r : Nat, p = 2^r := by
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨_, r, _, he, _⟩ := (locations i p hp).mp h
    exact ⟨r+3, he⟩
  · rintro ⟨r, rfl⟩
    refine ⟨_, sharp r ?_⟩
    match r with
    | 0 | 1 | 2 => simp at hp
    | s+3 =>
      have := Nat.two_pow_pos s
      simp only [Nat.pow_succ]
      omega

theorem unbounded (n : Nat) : ∃ i p, n < p ∧ Period i (2*p-4) p := by
  have ht : n+8 < 2^(n+8) := Nat.lt_two_pow_self
  exact ⟨_, 2^(n+8), by omega, sharp _ (by omega)⟩

end Examples.Hankel
