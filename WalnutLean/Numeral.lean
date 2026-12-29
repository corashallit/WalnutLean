import WalnutLean.Machine

/-!
# Equality to a binary numeral

Testing `x = 2^26` should not require one state per smaller integer. Keep only
prefixes of the target. The transition to the dead state is permanent because
deleting the low bit of any prefix leaves another prefix.
-/

namespace WalnutLean.Numeral

def prefixes (k : Nat) : List Nat :=
  if k = 0 then [0] else k :: prefixes (k/2)
termination_by k
decreasing_by omega

theorem self_mem (k : Nat) : k ∈ prefixes k := by
  rw [prefixes]
  split <;> simp_all

theorem zero_mem (k : Nat) : 0 ∈ prefixes k := by
  rw [prefixes]
  split
  · simp
  · exact List.mem_cons.mpr (.inr (zero_mem (k/2)))
termination_by k
decreasing_by omega

theorem half_mem (k x : Nat) (h : x ∈ prefixes k) : x/2 ∈ prefixes k := by
  rw [prefixes] at h ⊢
  split at h
  · rename_i e
    subst k
    simp at h
    subst x
    simp
  · rename_i e
    rw [if_neg e]
    rcases List.mem_cons.mp h with rfl | ht
    · exact List.mem_cons.mpr (.inr (self_mem _))
    · exact List.mem_cons.mpr (.inr (half_mem _ _ ht))
termination_by k
decreasing_by omega

/-- State `p+1` represents prefix `p`. Zero is the dead state. -/
def machine (k : Nat) : Machine 1 Nat where
  start := 1
  step q a :=
    let x := 2*(q-1) + digit a 0
    if q = 0 then 0 else if x ∈ prefixes k then x+1 else 0
  accept q := q == k+1

theorem run (k : Nat) (w : Word 1) :
    (machine k).run w = if values w 0 ∈ prefixes k then values w 0 + 1 else 0 := by
  induction w using snocInduction with
  | nil => rw [values_nil, if_pos (zero_mem _)]; rfl
  | snoc w a ih =>
    rw [Machine.run_snoc, ih, values_snoc]
    by_cases h : values w 0 ∈ prefixes k
    · simp [machine, h]
    · have bad : 2 * values w 0 + digit a 0 ∉ prefixes k := by
        intro he
        have d := digit_lt a 0
        have hp := half_mem k _ he
        rw [show (2 * values w 0 + digit a 0)/2 = values w 0 by omega] at hp
        exact h hp
      simp [machine, h, bad]

theorem recognizes (k : Nat) : (machine k).Recognizes (fun v => v 0 = k) := by
  intro w
  rw [Machine.accepts, run]
  by_cases h : values w 0 ∈ prefixes k
  · simp [machine, h]
  · have ne : values w 0 ≠ k := fun e => h (e.symm ▸ self_mem k)
    simp [machine, h, ne]

end WalnutLean.Numeral
