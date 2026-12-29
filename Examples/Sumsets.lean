import Examples.DigitSums
import Examples.SumData

/-!
# Four sumset calculations from Bell, Lidbetter and Shallit

Each query in SumData talks about a regular approximation. To get back
to the mathematical problem, prove a digit-count invariant for the
input table and read the exceptions off the output table.
-/

namespace Examples.Sumsets
open WalnutLean DigitSums SumData

def two (P : Nat → Prop) (n : Nat) := ∃ x y, n = x+y ∧ P x ∧ P y
def three (P : Nat → Prop) (n : Nat) := ∃ x y z, n = x+y+z ∧ P x ∧ P y ∧ P z

/- Two regular languages contained in digit-count conditions. -/

private theorem ge {n : Nat} (h : GE.wordGE.get n = 1) : excess n ≤ 0 := by
  have p := lower GE.wordGE 6 3 (fun i => [0,-1,0,0,1,0][i]?.getD 0) (-1) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  rcases p with rfl | p
  · simp
  · omega

private theorem lt {n : Nat} (h : LT.wordLT.get n = 1) : n = 0 ∨ 0 < excess n := by
  have p := lower LT.wordLT 5 4 (fun i => [0,1,0,2,0][i]?.getD 0) 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  omega

/-- Every natural number is a sum of at most two numbers with more
    ones than zeros. Zero fills an unused position. -/
theorem moreOnes (n : Nat) : two (fun i => i = 0 ∨ 0 < excess i) n := by
  obtain ⟨x, y, ⟨e, hx⟩, hy⟩ := LT.query n
  exact ⟨x, y, e, lt hx, lt hy⟩

theorem oneDoesNotSuffice : ¬ (2 = 0 ∨ 0 < excess 2) := by decide +kernel

/-- Having at least as many zeros as ones is enough for three summands,
    with exactly four exceptions. -/
theorem atLeastAsManyZeros (n : Nat) :
    three (fun i => excess i ≤ 0) n ↔ n ∉ [1,3,5,7] := by
  constructor
  · rintro ⟨x,y,z,rfl,hx,hy,hz⟩ bad
    simp at bad
    have even : ∀ i : Fin 8, excess i ≤ 0 → i.val % 2 = 0 := by decide +kernel
    have a : x % 2 = 0 := even ⟨x, by omega⟩ hx
    have b : y % 2 = 0 := even ⟨y, by omega⟩ hy
    have c : z % 2 = 0 := even ⟨z, by omega⟩ hz
    omega
  · intro ok
    have h := (except GE.m9 8 4 (fun n => n ∈ [1,3,5,7]) (by decide)
      (by intro n hn; simp; omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) n).mpr ok
    obtain ⟨x,y,z,⟨⟨e,hx⟩,hy⟩,hz⟩ := (GE.query_spec _).mp h
    rw [value] at e
    exact ⟨x,y,z,e,ge hx,ge hy,ge hz⟩

/- A regular overapproximation. Equal counts imply an even number
   of digits. A positive balanced expansion must contain a zero. -/

private def over (n q : Nat) : Prop :=
  (q = 0 ∧ n = 0) ∨
  (q = 1 ∧ 0 < excess n ∧ excess n % 2 = 1) ∨
  (q = 3 ∧ 0 < excess n ∧ excess n % 2 = 0) ∨
  (q = 2 ∧ excess n % 2 = 0) ∨
  (q = 4 ∧ excess n % 2 = 1)

theorem balanced_sub {n : Nat} (h : excess n = 0) : OV.wordOV.get n = 1 := by
  have p : over n (OV.wordOV.state n) := by
    apply invariant
    · exact .inl ⟨rfl,rfl⟩
    · intro m q b hb hm ih
      unfold over at ih ⊢
      rw [excess_push _ _ hb hm]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
        rcases ih with ⟨rfl,rfl⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
        simp [OV.wordOV, Packed.get, delta] <;> omega
  have e : OV.wordOV.state n = 0 ∨ OV.wordOV.state n = 2 := by unfold over at p; omega
  unfold Binary.get
  rcases e with a | a <;> rw [a] <;> decide +kernel

/-- Binary 111 followed by k pairs of ones. -/
def ones (k : Nat) := 2^(2*k+3) - 1

theorem ones_step (k : Nat) : ones (k+1) = 2*(2*ones k+1)+1 := by
  unfold ones
  rw [show 2*(k+1)+3 = 2*k+3+1+1 by omega, Nat.pow_succ, Nat.pow_succ]
  have := Nat.two_pow_pos (2*k+3)
  omega

theorem state_of_ones (k : Nat) : OV.m7.run (bits (ones k)) = 5 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [ones_step, push _ _ (by decide) (by omega), push _ _ (by decide) (by omega),
        Machine.run_snoc, Machine.run_snoc, ih]
    decide +kernel

theorem missed (k : Nat) : ¬two (fun i => excess i = 0) (ones k) := by
  have h : OV.m7.accepts (bits (ones k)) := by
    rw [Machine.accepts, state_of_ones]
    decide +kernel
  rintro ⟨x,y,e,hx,hy⟩
  exact (OV.query_spec _).mp h ⟨x,y,⟨(value _).trans e,balanced_sub hx⟩,balanced_sub hy⟩

theorem unbounded (N : Nat) : ∃ n, N < n ∧ ¬two (fun i => excess i = 0) n := by
  refine ⟨ones N, ?_, missed N⟩
  unfold ones
  have := Nat.lt_two_pow_self (n := 2*N+3)
  omega

/- In a totally balanced binary expansion, every prefix has at least as
   many ones as zeros and the complete word has equally many of each. -/

def balanced (n : Nat) := excess n = 0 ∧ ∀ k : Nat, 0 ≤ excess (n / 2^k)

private def level (q : Nat) : Int := [0,1,0,2,3,0][q]?.getD 0

theorem tb_sound {n : Nat} (yes : TB.wordTB.get n = 1) : balanced n := by
  let P (m q : Nat) := q < 6 ∧ (m ≠ 0 → q ≠ 0) ∧ (q ≠ 5 →
    excess m = level q ∧ ∀ k : Nat, 0 ≤ excess (m / 2^k))
  have h : P n (TB.wordTB.state n) := by
    apply invariant
    · simp [P, TB.wordTB, level]
    · rintro m q b hb hm ⟨hq,h0,ih⟩
      have transitions : ∀ i : Fin 6, ∀ a : Fin 2, i.val ≠ 0 ∨ a.val ≠ 0 →
          let j := TB.wordTB.step i a
          j < 6 ∧ j ≠ 0 ∧ (j ≠ 5 → i.val ≠ 5 ∧
            level j = level i + delta a ∧ 0 ≤ level j) := by decide +kernel
      have tr := transitions ⟨q,hq⟩ ⟨b,hb⟩ (by simp; omega)
      refine ⟨tr.1, fun _ => tr.2.1, fun live => ?_⟩
      obtain ⟨good, change, nonneg⟩ := tr.2.2 live
      obtain ⟨eq, pref⟩ := ih good
      have e : excess (2*m+b) = level (TB.wordTB.step q b) := by
        rw [excess_push _ _ hb hm, eq]
        exact change.symm
      refine ⟨e, ?_⟩
      rintro (_ | k)
      · simpa [e] using nonneg
      · rw [Nat.pow_succ, Nat.mul_comm (2^k), ← Nat.div_div_eq_div_mul, show (2*m+b)/2=m by omega]
        exact pref k
  have out : ∀ i : Fin 6, TB.wordTB.output i = 1 → i.val ≠ 5 ∧ level i = 0 :=
    by decide +kernel
  obtain ⟨live,zero⟩ := out ⟨_,h.1⟩ yes
  exact ⟨(h.2.2 live).1.trans zero, (h.2.2 live).2⟩

def exceptions := [8,18,28,38,40,82,166]

private def small (i : Fin 9) := [0,2,10,12,42,44,50,52,56][i.val]?.getD 0

private theorem short {m : Nat} (le : m ≤ 166) (ok : balanced m) : ∃ i, m = small i := by
  have check : ∀ x : Fin 167, excess x = 0 → (∀ k : Fin 8, 0 ≤ excess (x.val/2^k.val)) →
      ∃ i, x.val = small i := by decide +kernel
  exact check ⟨m,by omega⟩ ok.1 fun k => ok.2 k

theorem totallyBalanced (n : Nat) : three balanced (2*n) ↔ 2*n ∉ exceptions := by
  constructor
  · rintro ⟨x,y,z,e,hx,hy,hz⟩ bad
    have top : 2*n ≤ 166 := by simp [exceptions] at bad; omega
    obtain ⟨i,rfl⟩ := short (by omega) hx
    obtain ⟨j,rfl⟩ := short (by omega) hy
    obtain ⟨k,rfl⟩ := short (by omega) hz
    have no : ∀ i j k, small i + small j + small k ∉ exceptions := by decide +kernel
    exact no i j k (e ▸ bad)
  · intro ok
    have h := (except TB.m9 84 6 (fun i => 2*i ∈ exceptions) (by decide)
      (by intro m hm; simp [exceptions]; omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) n).mpr ok
    obtain ⟨x,y,z,⟨⟨e,hx⟩,hy⟩,hz⟩ := (TB.query_spec _).mp h
    rw [value] at e
    exact ⟨x,y,z,e,tb_sound hx,tb_sound hy,tb_sound hz⟩

end Examples.Sumsets
