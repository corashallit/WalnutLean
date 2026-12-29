import Examples.ProjectionLimits
import Examples.PrefixBound
import WalnutLean.Letter

/-!
# A small test that is expensive to read backwards

Ignore initial zeros. Starting at the first one, inspect the (r+1)-st
following bit. Accept when it is zero or missing. There are r+4 states.
A right-to-left reader has to remember all r+1 bits, since a prefix can
make any one of those bits decisive.
-/

namespace Examples.Guard

open WalnutLean Examples.ProjectionLimits

def step (r q d : Nat) : Nat :=
  if q = 0 then if d = 0 then 0 else r+1
  else if q = 1 then r+2+d
  else if q ≤ r+1 then q-1 else q

def word (r : Nat) : Binary where
  start := 0
  step := step r
  output q := if q = r+3 then 1 else 0

theorem padded (r : Nat) : (word r).Padded := by
  simp [Binary.Padded, word, step]

def Test (r z : Nat) : Prop := (word r).get z = 0

theorem zero (r : Nat) : Test r 0 := by
  rw [Test, Binary.get, Binary.state_zero]
  simp [word]

def answer (r : Nat) : Machine 2 Nat := (word r).letter 1 0

theorem correct (r : Nat) : (answer r).Recognizes (fun v => Test r (v 1)) :=
  Binary.letter_eq (padded r) 1 0

theorem small (r : Nat) {n : Nat} (i : Fin n) (w : Word n) :
    ((word r).letter i 0).run w < r+4 := by
  induction w using snocInduction with
  | nil => change 0 < r+4; omega
  | snoc w a ih =>
    rw [Machine.run_snoc]
    have := digit_lt a i
    change step r _ (digit a i) < r+4
    unfold step
    split <;> split <;> try split
    all_goals omega

private def col (x : Nat) : Col 2 := if x%2 = 0 then 0 else 2

private def bits : Nat → Nat → Word 2
  | 0, _ => []
  | n+1, x => col x :: bits n (x/2)

private def test (r q : Nat) (w : Word 2) :=
  (answer r).accept (w.foldl (answer r).step q) = true

private theorem freeze {r q : Nat} (hq : r+1 < q) (w : Word 2) :
    test r q w ↔ q ≠ r+3 := by
  have h : w.foldl (answer r).step q = q := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have e : (answer r).step q a = q := by
        change step r q _ = q
        simp [step, show q ≠ 0 by omega, show q ≠ 1 by omega, show ¬ q ≤ r+1 by omega]
      rw [List.foldl_cons, e, ih]
  rw [test, h]
  simp [answer, Binary.letter, word]

private theorem first (r n x : Nat) : test r 1 (bits (n+1) x) ↔ x%2 = 0 := by
  have d : digit (col x) 1 = x%2 := by
    unfold col
    split
    · rw [show digit (0 : Col 2) 1 = 0 by decide]; omega
    · rw [show digit (2 : Col 2) 1 = 1 by decide]; omega
  have e : (answer r).step 1 (col x) = r+2+x%2 := by
    change step r 1 _ = _
    simp [step, d]
  rw [bits]
  change test r ((answer r).step 1 (col x)) _ ↔ _
  rw [e, freeze (by omega)]
  omega

private theorem count {r q : Nat} (hq : 1 ≤ q) (hr : q ≤ r) (a : Col 2) :
    (answer r).step (q+1) a = q := by
  change step r (q+1) (digit a 1) = q
  simp [step, show q ≠ 0 by omega, hr]

private theorem distinguish {r n x y : Nat} (hr : n ≤ r+1) (hx : x < 2^n) (hy : y < 2^n)
    (same : ∀ q, 1 ≤ q → q ≤ n → (test r q (bits n x) ↔ test r q (bits n y))) :
    x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have low := same 1 (by omega) (by omega)
    rw [first, first] at low
    rw [Nat.pow_succ] at hx hy
    have high : x/2 = y/2 := by
      apply ih (by omega) (by omega) (by omega)
      intro q hq h
      have step := same (q+1) (by omega) (by omega)
      simp only [bits, test, List.foldl_cons, count hq (by omega : q ≤ r)] at step
      exact step
    omega

private theorem reachable {r q : Nat} (hq : 1 ≤ q) (hr : q ≤ r+1) :
    ∃ p : Word 2, (answer r).run p = q := by
  suffices ∀ k, k ≤ r → ∃ p : Word 2, (answer r).run p = r+1-k by
    simpa only [show r+1-(r+1-q) = q by omega] using this (r+1-q) (by omega)
  intro k hk
  induction k with
  | zero =>
    refine ⟨[2], ?_⟩
    change step r 0 (digit (2 : Col 2) 1) = r+1-0
    simp [step, show digit (2 : Col 2) 1 = 1 by decide]
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    refine ⟨p ++ [0], ?_⟩
    rw [Machine.run_snoc, hp, show r+1-k = r+1-(k+1)+1 by omega]
    exact count (by omega) (by omega) _

theorem suffix_lower {r : Nat} {A : Machine 3 Nat} {B : Machine 2 Nat}
    {g : Machine.Suffix 2} {ps : List (List Bool)}
    (answer_ok : B.Recognizes (fun v => Test r (v 1)))
    (ok : A.suffix B g ps = true) (sound : ∀ w, A.image w → B.accepts w) :
    2^(r+1) ≤ g.size := by
  apply PrefixBound.le_of_fin_injection (fun i =>
    ⟨index g (bits (r+1) i.val), (read_backwards ok sound _).1⟩)
  intro i j h
  have e : index g (bits (r+1) i.val) = index g (bits (r+1) j.val) := congrArg Fin.val h
  apply Fin.ext
  apply distinguish (Nat.le_refl _) i.isLt j.isLt
  intro q hq hr
  obtain ⟨p, hp⟩ := reachable hq hr
  have agree := context ok sound e p
  have transfer (w : Word 2) : B.accepts (p ++ w) ↔ test r q w := by
    rw [answer_ok _, ← correct r _, Machine.accepts, Machine.run, List.foldl_append,
        show p.foldl (answer r).step (answer r).start = q from hp]
    rfl
  rwa [transfer, transfer] at agree

end Examples.Guard
