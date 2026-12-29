import Examples.Hankel

/-!
# How often the extremal factors start

Every aligned interval of 2p possible starts contains exactly one. The
period p is the least period. The alignment is essential to the count.
-/

namespace Examples.Hankel

open WalnutLean Locations

/-- Exactly one of two consecutive comparisons at an even index succeeds. -/
theorem alternate (t : Nat) : Good (2*t) ↔ ¬ Good (2*t+1) := by
  unfold Good
  rw [fold_even, fold_odd, show 2*t+1+1 = 2*(t+1) by omega, fold_even]
  have eq : low (t+1) = !low t := by
    unfold low
    by_cases h : t%2 = 1 <;> simp [h] <;> omega
  rw [eq]
  cases low t <;> cases fold t <;> decide

private theorem in_block {k t p : Nat} (hp : 8 ≤ p) :
    (2*t*p ≤ k*p + p/2 - 2 ∧ k*p + p/2 - 2 < (2*t+2)*p) ↔
    (k = 2*t ∨ k = 2*t+1) := by
  have next : (k+1)*p = k*p+p := Nat.succ_mul k p
  constructor
  · intro h
    by_cases h₁ : k+1 ≤ 2*t
    · have := Nat.mul_le_mul_right p h₁
      omega
    by_cases h₂ : 2*t+2 ≤ k
    · have := Nat.mul_le_mul_right p h₂
      omega
    omega
  · intro h
    have := Nat.mul_le_mul_right p (show 2*t ≤ k by omega)
    have := Nat.mul_le_mul_right p (show k+1 ≤ 2*t+2 by omega)
    omega

/-- For each power of two p ≥ 8 there is exactly one extremal starting
    position in [2tp,(2t+2)p), for every t. -/
theorem one_per_block (t p : Nat) (hp : 8 ≤ p) (hpow : ∃ r : Nat, p = 2^r) :
    ∃ i, 2*t*p ≤ i ∧ i < (2*t+2)*p ∧ Period i (2*p-4) p ∧
      ∀ j, 2*t*p ≤ j → j < (2*t+2)*p → Period j (2*p-4) p → j = i := by
  have hp' : 6 ≤ p := by omega
  obtain ⟨j, hj⟩ := (periods p hp').mpr hpow
  obtain ⟨_, r, _, hr, _⟩ := (locations j p hp').mp hj
  have choice : ∃ k, (k = 2*t ∨ k = 2*t+1) ∧ Good k := by
    by_cases h : Good (2*t)
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, Classical.byContradiction fun hn => h ((alternate t).mpr hn)⟩
  obtain ⟨k, sk, hk⟩ := choice
  have bounds := (in_block (k := k) (t := t) hp).mpr sk
  refine ⟨k*p+p/2-2, bounds.1, bounds.2,
    (locations _ p hp').mpr ⟨k, r, hk, hr, rfl⟩, ?_⟩
  intro y hlo hhi hy
  obtain ⟨l, _, hl, _, rfl⟩ := (locations y p hp').mp hy
  have sl := (in_block (k := l) (t := t) hp).mp ⟨hlo, hhi⟩
  rcases sk with rfl | rfl <;> rcases sl with rfl | rfl
  · rfl
  · exact False.elim ((alternate t).mp hk hl)
  · exact False.elim ((alternate t).mp hl hk)
  · rfl

/-- A shorter period would violate squarefreeness or the length bound. -/
theorem least_period (i p : Nat) (hp : 8 ≤ p) (q : Nat)
    (hq : 1 ≤ q) (h : Period i (2*p-4) q) : p ≤ q := by
  apply Classical.byContradiction
  intro hlt
  by_cases hbig : 6 ≤ q
  · exact upper i q hbig (fun j hj he => h j hj (by omega))
  · exact squarefree i q hq (fun j hj he => h j hj (by omega))

end Examples.Hankel
