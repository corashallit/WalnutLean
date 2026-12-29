import Examples.SuffixBound
import Examples.SuffixMinimum

/-!
# The prefix lower bound is sharp

Each label records a pre-witness state and one possible age per yes in a
packed history. On a new digit we shift the history, then replace it by
a packed one with a subset of its yeses. The current answer is preserved,
so we also know when a fresh witness may start.
-/

namespace Examples.PrefixOptimal

open WalnutLean Examples.StateBound Examples.TwoDistances
open Examples.Histories (M history select_spec)

private instance (i x : Nat) : Decidable (P i x) := by unfold P; infer_instance

private def mode (x : Nat) := if P 0 x then 0 else 1

def states (r x : Nat) : List Nat :=
  mode x :: (((List.range (r+2)).filter fun i => decide (P i x)).map fun i => i+2)

private theorem mem {q r x : Nat} :
    q ∈ states r x ↔ q = mode x ∨ ∃ i, i < r+2 ∧ P i x ∧ i+2 = q := by
  simp [states, and_assoc]

private theorem phase_mode (x d : Nat) (hd : d < 2) :
    phase (mode x) d = mode (2*x+d) := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp [phase, mode, yes]
  · by_cases h : P 0 x <;> simp [phase, mode, odd_zero, h]

private theorem inherit_state (r x : Nat) (a : Col 1) (q : Nat)
    (h : q ∈ states r (2*x + digit a 0)) :
    ∃ t ∈ states r x, ∃ b, (source r).step t (pushBit a b) = q := by
  have m : mode x ∈ states r x := mem.mpr (.inl rfl)
  have small : mode x < 2 := by unfold mode; split <;> decide
  have hd := digit_lt a 0
  rcases mem.mp h with rfl | ⟨i, hi, p, rfl⟩
  · refine ⟨_, m, false, ?_⟩
    rw [SuffixBound.step, next, if_pos small, if_pos (by decide), phase_mode _ _ hd]
  · cases i with
    | zero =>
      refine ⟨_, m, true, ?_⟩
      rw [SuffixBound.step, next, if_pos small, if_neg (by decide), phase_mode _ _ hd,
          mode, if_pos p]
      rfl
    | succ i =>
      rw [half, show (2*x+digit a 0)/2 = x by omega] at p
      refine ⟨i+2, mem.mpr (.inr ⟨i, by omega, p, rfl⟩), false, ?_⟩
      rw [SuffixBound.step, next, if_neg (by omega), if_pos ⟨rfl, by omega⟩]

private theorem prune (r x : Nat) :
    states r (history r (Histories.select r x)) ⊆ states r x := by
  obtain ⟨_, agree, sub⟩ := select_spec r x
  intro q h
  rcases mem.mp h with h | ⟨i, hi, p, e⟩
  · exact mem.mpr (.inl (by simpa only [mode, agree] using h))
  · exact mem.mpr (.inr ⟨i, hi, sub i hi p, e⟩)

private theorem some_yes (r x : Nat) : P r x ∨ P (r+1) x := by
  induction r generalizing x with
  | zero => exact if h : P 0 x then .inl h else .inr (after_no x h)
  | succ r ih =>
    rw [half r x, half (r+1) x]
    exact ih (x/2)

def graph (r : Nat) : Machine.Lower 1 where
  size := M (r+3)
  label i := (0, states r (history r i))
  edge i a := Histories.select r (2 * history r i + digit a 0)

private def startPath (q : Nat) :=
  if q = 0 then [] else SuffixBound.path (q-2)

def paths (r : Nat) := (states r (history r 0)).map startPath

private theorem root (r : Nat) :
    (graph r).label 0 = ((constant 1 true).start,
      (paths r).map fun p => (source r).run (Machine.hidden 1 p)) := by
  have h (q) (hq : q ∈ states r (history r 0)) :
      (source r).run (Machine.hidden 1 (startPath q)) = q := by
    rcases mem.mp hq with rfl | ⟨i, hi, _, rfl⟩
    · rw [mode, if_pos (Histories.start r)]
      rfl
    · rw [startPath, if_neg (by omega), Nat.add_sub_cancel_right,
          SuffixBound.reach _ _ (by omega)]
  have e : (paths r).map (fun p => (source r).run (Machine.hidden 1 p)) =
      (states r (history r 0)).map id := by
    rw [paths, List.map_map]
    exact List.map_congr_left (fun {q} hq => h q hq)
  rw [e, List.map_id]
  rfl

theorem upper (r : Nat) :
    (source r).backward (constant 1 true) (graph r) (paths r) = true := by
  apply Machine.backward_intro
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (select_spec r 0).1
  · exact root r
  · intro i _ _
    rcases some_yes r (history r i) with h | h
    · exact ⟨r+2, mem.mpr (.inr ⟨r, by omega, h, rfl⟩), by simp [source]⟩
    · exact ⟨r+3, mem.mpr (.inr ⟨r+1, by omega, h, rfl⟩), by simp [source]⟩
  · intro i _ a
    refine ⟨(select_spec _ _).1, rfl, ?_⟩
    exact fun q hq => inherit_state r (history r i) a q (prune _ _ hq)

end Examples.PrefixOptimal
