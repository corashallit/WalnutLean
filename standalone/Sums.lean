import Std

-- Four sumset calculations of Bell, Lidbetter and Shallit, arXiv:1804.07996.
-- Read Examples.DigitSums for the definitions and Examples.Sumsets at the end
-- for the proofs that use the generated Walnut results.
-- https://github.com/corashallit/WalnutLean/blob/main/docs/Sums.md

-- WalnutLean.Digits
/-!
# Synchronous binary words, most significant column first

Track 0 is the low bit **within a column**. A word may be empty and may start
with zeros. Thus different words can name the same tuple of natural numbers.
-/

namespace WalnutLean

abbrev Col (n : Nat) := Fin (2 ^ n)
abbrev Word (n : Nat) := List (Col n)
abbrev Env (n : Nat) := Fin n → Nat

variable {n m : Nat}

def digit (a : Col n) (i : Fin n) : Nat := (a.val.testBit i.val).toNat

theorem digit_lt (a : Col n) (i : Fin n) : digit a i < 2 := by
  unfold digit
  cases a.val.testBit i.val <;> decide

def blank (n : Nat) : Col n := ⟨0, Nat.two_pow_pos _⟩

@[simp] theorem digit_blank (i : Fin n) : digit (blank n) i = 0 := by
  simp [blank, digit]

def pushBit (a : Col n) (b : Bool) : Col (n+1) :=
  ⟨2 * a.val + b.toNat, by
    have := a.isLt
    rw [Nat.pow_succ]
    cases b <;> simp <;> omega⟩

def dropBit (a : Col (n+1)) : Col n :=
  ⟨a.val / 2, by
    have h := a.isLt
    have he : 2 ^ (n+1) = 2 ^ n * 2 := Nat.pow_succ _ _
    omega⟩

@[simp] theorem drop_push (a : Col n) (b : Bool) : dropBit (pushBit a b) = a := by
  apply Fin.ext
  simp only [dropBit, pushBit]
  cases b <;> simp <;> omega

@[simp] theorem digit_push_zero (a : Col n) (b : Bool) :
    digit (pushBit a b) 0 = b.toNat := by
  simp only [digit, pushBit, Fin.val_zero, Nat.testBit_zero]
  cases b <;> simp <;> omega

theorem digit_succ (a : Col (n+1)) (i : Fin n) :
    digit a i.succ = digit (dropBit a) i := by
  simp [digit, Nat.testBit_succ, dropBit]

/-- Build a column in the order given by a function on the track indices. -/
def select (a : Col n) : {m : Nat} → (Fin m → Fin n) → Col m
  | 0, _ => blank 0
  | _ + 1, f => pushBit (select a (fun i => f i.succ)) (a.val.testBit (f 0).val)

@[simp] theorem digit_select (a : Col n) (f : Fin m → Fin n) (i : Fin m) :
    digit (select a f) i = digit a (f i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [select, digit_push_zero]; rfl
    | succ i => rw [select, digit_succ, drop_push, ih]

def values (w : Word n) : Env n := fun i => w.foldl (fun v a => 2*v + digit a i) 0

@[simp] theorem values_nil (i : Fin n) : values [] i = 0 := rfl

@[simp] theorem values_snoc (w : Word n) (a : Col n) (i : Fin n) :
    values (w ++ [a]) i = 2 * values w i + digit a i := by
  simp [values, List.foldl_append]

theorem snocInduction {α : Type} {P : List α → Prop} (w : List α)
    (nil : P []) (snoc : ∀ (u : List α) (a : α), P u → P (u ++ [a])) : P w := by
  suffices ∀ t, P (List.reverse t) by simpa using this w.reverse
  intro t
  induction t with
  | nil => exact nil
  | cons a u ih => simpa using snoc _ a ih

@[simp] theorem values_pad (k : Nat) (w : Word n) :
    values (List.replicate k (blank n) ++ w) = values w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simpa [values, List.replicate_succ] using congrFun ih i

theorem values_drop (w : Word (n+1)) (i : Fin n) :
    values (w.map dropBit) i = values w i.succ := by
  induction w using snocInduction with
  | nil => rfl
  | snoc u a ih => simp [digit_succ, ih]

theorem values_select (w : Word n) (f : Fin m → Fin n) :
    values (w.map (fun a => select a f)) = fun i => values w (f i) := by
  funext i
  induction w using snocInduction with
  | nil => rfl
  | snoc u a ih => simp [ih]

def extend (x : Nat) (v : Env n) : Env (n+1) := Fin.cases x v

@[simp] theorem extend_zero (x : Nat) (v : Env n) : extend x v 0 = x := rfl

@[simp] theorem extend_succ (x : Nat) (v : Env n) (i : Fin n) :
    extend x v i.succ = v i := by simp [extend]

theorem values_extend {w : Word n} {u : Word (n+1)} {k : Nat}
    (h : u.map dropBit = List.replicate k (blank n) ++ w) :
    values u = extend (values u 0) (values w) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [← values_drop, h, values_pad, extend_succ]

private theorem split_bit (x : Nat) :
    2 * (x / 2) + (decide (x % 2 = 1)).toNat = x := by
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

/-- A hidden number may require more digits than every visible input. -/
theorem lift_number (w : Word n) (x : Nat) :
    ∃ u : Word (n+1), ∃ k : Nat, values u 0 = x ∧
      u.map dropBit = List.replicate k (blank n) ++ w := by
  induction w using snocInduction generalizing x with
  | nil =>
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases hx : x = 0
      · exact ⟨[], 0, hx.symm, rfl⟩
      obtain ⟨u, k, hu, hk⟩ := ih (x / 2) (by omega)
      refine ⟨u ++ [pushBit (blank n) (decide (x % 2 = 1))], k+1, ?_, ?_⟩
      · rw [values_snoc, hu, digit_push_zero, split_bit]
      · simp [hk, List.replicate_succ']
  | snoc w a ih =>
    obtain ⟨u, k, hu, hk⟩ := ih (x / 2)
    refine ⟨u ++ [pushBit a (decide (x % 2 = 1))], k, ?_, ?_⟩
    · rw [values_snoc, hu, digit_push_zero, split_bit]
    · simp [hk]

theorem exists_word (v : Env n) : ∃ w : Word n, values w = v := by
  induction n with
  | zero => exact ⟨[], funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (fun i => v i.succ)
    obtain ⟨u, k, hu, hk⟩ := lift_number w (v 0)
    refine ⟨u, ?_⟩
    rw [values_extend hk, hu, hw]
    funext i
    cases i using Fin.cases <;> simp

end WalnutLean

-- WalnutLean.Machine
/-!
# Finite witnesses for statements about unbounded words

A graph supplies a label at each node and an edge for every input column. The
checker only inspects local conditions. Induction in Lean extends them to words
of every length. No enumeration of the ambient state space is required.
-/

namespace WalnutLean

variable {n m : Nat} {Q R S : Type}

/-- A total machine. The certificate bounds the part of the state space we use. -/
structure Machine (n : Nat) (Q : Type) where
  start : Q
  step : Q → Col n → Q
  accept : Q → Bool

namespace Machine

def run (A : Machine n Q) (w : Word n) := w.foldl A.step A.start

def accepts (A : Machine n Q) (w : Word n) : Prop := A.accept (A.run w) = true

def Recognizes (A : Machine n Q) (P : Env n → Prop) : Prop :=
  ∀ w, A.accepts w ↔ P (values w)

@[simp] theorem run_nil (A : Machine n Q) : A.run [] = A.start := rfl

@[simp] theorem run_snoc (A : Machine n Q) (w : Word n) (a : Col n) :
    A.run (w ++ [a]) = A.step (A.run w) a := by simp [run, List.foldl_append]

theorem run_pad (A : Machine n Q) (zero : A.step A.start (blank n) = A.start)
    (k : Nat) (w : Word n) :
    A.run (List.replicate k (blank n) ++ w) = A.run w := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [run, List.replicate_succ, zero] using ih

def pre (A : Machine n Q) (f : Col m → Col n) : Machine m Q where
  start := A.start
  step q a := A.step q (f a)
  accept := A.accept

theorem run_pre (A : Machine n Q) (f : Col m → Col n) (w : Word m) :
    (A.pre f).run w = A.run (w.map f) := by simp [pre, run, List.foldl_map]

def reindex (A : Machine n Q) (f : Fin n → Fin m) : Machine m Q :=
  A.pre fun a => select a f

def compl (A : Machine n Q) : Machine n Q :=
  { A with accept := fun q => !(A.accept q) }

def inter (A : Machine n Q) (B : Machine n R) : Machine n (Q × R) where
  start := (A.start, B.start)
  step p a := (A.step p.1 a, B.step p.2 a)
  accept p := A.accept p.1 && B.accept p.2

@[simp] theorem run_inter (A : Machine n Q) (B : Machine n R) (w : Word n) :
    (A.inter B).run w = (A.run w, B.run w) := by
  induction w using snocInduction with
  | nil => rfl
  | snoc u a ih => rw [run_snoc, ih, run_snoc, run_snoc]; rfl

namespace Recognizes

variable {A : Machine n Q} {B : Machine n R} {P D : Env n → Prop}

theorem reindex (h : A.Recognizes P) (f : Fin n → Fin m) :
    (A.reindex f).Recognizes (fun v => P (fun i => v (f i))) := by
  intro w
  unfold Machine.reindex accepts
  rw [run_pre]
  exact (h _).trans (by rw [values_select])

theorem compl (h : A.Recognizes P) : A.compl.Recognizes (fun v => ¬ P v) := by
  intro w
  change A.compl.accepts w ↔ ¬ P (values w)
  rw [← h w]
  simp [accepts, Machine.compl, run]

theorem inter (h : A.Recognizes P) (g : B.Recognizes D) :
    (A.inter B).Recognizes (fun v => P v ∧ D v) := by
  intro w
  change (A.inter B).accepts w ↔ P (values w) ∧ D (values w)
  rw [← h w, ← g w]
  unfold accepts
  rw [run_inter]
  exact Bool.and_eq_true_iff

theorem all (h : A.Recognizes P) (ha : ∀ w, A.accepts w) (v : Env n) : P v := by
  obtain ⟨w, rfl⟩ := exists_word v
  exact (h w).mp (ha w)

theorem none (h : A.Recognizes P) (ha : ∀ w, ¬ A.accepts w) (v : Env n) : ¬ P v := by
  obtain ⟨w, rfl⟩ := exists_word v
  exact fun hp => ha w ((h w).mpr hp)

end Recognizes
end Machine

/-- Natural-number loop, separated from its use so we can kernel-reduce it. -/
def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k+1, f => f k && every k f

theorem every_spec {k : Nat} {f : Nat → Bool} (h : every k f = true) :
    ∀ i, i < k → f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = k
    · exact he.symm ▸ h.1
    · exact ih h.2 i (by omega)

def allCols (n : Nat) (f : Col n → Bool) : Bool :=
  every (2^n) (fun i => f ⟨i % 2^n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

theorem allCols_spec {f : Col n → Bool} (h : allCols n f = true) (a : Col n) :
    f a = true := by
  have ha := every_spec h a.val a.isLt
  simpa [Nat.mod_eq_of_lt a.isLt] using ha

/-- The node indices are in [0, size), with root 0. The label type is arbitrary. -/
structure Cover (n : Nat) (S : Type) where
  size : Nat
  label : Nat → S
  edge : Nat → Col n → Nat

def Cover.check (g : Cover n S) (ok : S → Bool) (next : S → Col n → S → Bool) : Bool :=
  (Nat.ble 1 g.size) && every g.size fun i =>
    ok (g.label i) && allCols n fun a =>
      let j := g.edge i a
      (Nat.ble j.succ g.size) && next (g.label i) a (g.label j)

theorem Cover.induct {g : Cover n S} {ok : S → Bool} {next : S → Col n → S → Bool}
    (checked : g.check ok next = true)
    (P : Word n → S → Prop)
    (init : P [] (g.label 0))
    (step : ∀ w s a t, P w s → next s a t = true → P (w ++ [a]) t)
    (w : Word n) : ∃ s, P w s ∧ ok s = true := by
  rw [Cover.check, Bool.and_eq_true] at checked
  have h : ∃ i, i < g.size ∧ P w (g.label i) := by
    induction w using snocInduction with
    | nil => exact ⟨0, Nat.le_of_ble_eq_true checked.1, init⟩
    | snoc u a ih =>
      obtain ⟨i, hi, hp⟩ := ih
      have he := allCols_spec (Bool.and_eq_true_iff.mp (every_spec checked.2 i hi)).2 a
      rw [Bool.and_eq_true] at he
      exact ⟨_, Nat.le_of_ble_eq_true he.1, step _ _ _ _ hp he.2⟩
  obtain ⟨i, hi, hp⟩ := h
  exact ⟨_, hp, (Bool.and_eq_true_iff.mp (every_spec checked.2 i hi)).1⟩

namespace Machine

/-- The same checker supports equality, inclusion, and disjointness. -/
def compare [BEq Q] [BEq R] (A : Machine n Q) (B : Machine n R)
    (g : Cover n (Q × R)) (r : Bool → Bool → Bool) : Bool :=
  (g.label 0 == (A.start, B.start)) &&
    g.check (fun p => r (A.accept p.1) (B.accept p.2))
      (fun p a q => q == (A.step p.1 a, B.step p.2 a))

theorem compare_sound [BEq Q] [LawfulBEq Q] [BEq R] [LawfulBEq R]
    {A : Machine n Q} {B : Machine n R} {g : Cover n (Q × R)} {r : Bool → Bool → Bool}
    (h : A.compare B g r = true) (w : Word n) :
    r (A.accept (A.run w)) (B.accept (B.run w)) = true := by
  rw [compare, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, hr⟩ := Cover.induct h.2 (fun u s => s = (A.run u, B.run u))
    h.1 (by
      intro u p a q hp he
      rw [beq_iff_eq] at he
      rw [he, hp, run_snoc, run_snoc]) w
  rwa [hs] at hr

/-- Only equivalence matters here. Minimality of B is never assumed. -/
theorem Recognizes.transfer [BEq Q] [LawfulBEq Q] [BEq R] [LawfulBEq R]
    {A : Machine n Q} {P : Env n → Prop} (h : A.Recognizes P)
    (B : Machine n R) (g : Cover n (Q × R))
    (check : A.compare B g (· == ·) = true) : B.Recognizes P := by
  intro w
  have e : A.accept (A.run w) = B.accept (B.run w) := by
    simpa using compare_sound check w
  rw [← h w]
  unfold accepts
  rw [e]

end Machine
end WalnutLean

-- WalnutLean.Sequence
/-!
# Automatic sequences

A sequence is interpreted at a natural index via its canonical binary expansion.
The zero-loop hypothesis connects this to the padded words read by acceptors.
-/

namespace WalnutLean

structure Binary where
  start : Nat
  step : Nat → Nat → Nat
  output : Nat → Nat

namespace Binary

def state (M : Binary) (i : Nat) : Nat :=
  if h : i = 0 then M.start else M.step (state M (i / 2)) (i % 2)
termination_by i
decreasing_by omega

def get (M : Binary) (i : Nat) := M.output (M.state i)

@[simp] theorem state_zero (M : Binary) : M.state 0 = M.start := by rw [state]; rfl

def Padded (M : Binary) : Prop := M.step M.start 0 = M.start

theorem state_append {M : Binary} (h : M.Padded) (i b : Nat) (hb : b < 2) :
    M.state (2 * i + b) = M.step (M.state i) b := by
  by_cases h0 : 2 * i + b = 0
  · rw [show i = 0 by omega, show b = 0 by omega, Nat.mul_zero, Nat.add_zero, state_zero]
    exact h.symm
  rw [state, dif_neg h0, show (2*i+b) / 2 = i by omega, show (2*i+b) % 2 = b by omega]

variable {n : Nat}

/-- Run two copies on any two tracks and compare their outputs. -/
def compare (M : Binary) (i j : Fin n) (eq : Bool) : Machine n (Nat × Nat) where
  start := (M.start, M.start)
  step q a := (M.step q.1 (digit a i), M.step q.2 (digit a j))
  accept q := (M.output q.1 == M.output q.2) == eq

theorem compare_run {M : Binary} (h : M.Padded) (i j : Fin n) (eq : Bool) (w : Word n) :
    (M.compare i j eq).run w = (M.state (values w i), M.state (values w j)) := by
  induction w using snocInduction with
  | nil => simp [compare]
  | snoc u a ih =>
    rw [Machine.run_snoc, ih, values_snoc, values_snoc,
        state_append h _ _ (digit_lt a i), state_append h _ _ (digit_lt a j)]
    rfl

theorem compare_eq {M : Binary} (h : M.Padded) (i j : Fin n) :
    (M.compare i j true).Recognizes (fun v => M.get (v i) = M.get (v j)) := by
  intro w
  rw [Machine.accepts, compare_run h]
  simp [compare, get]

theorem compare_ne {M : Binary} (h : M.Padded) (i j : Fin n) :
    (M.compare i j false).Recognizes (fun v => M.get (v i) ≠ M.get (v j)) := by
  intro w
  rw [Machine.accepts, compare_run h]
  simp [compare, get]

end Binary
end WalnutLean

-- Examples.DigitSums
/-!
# Reading a one-variable Walnut answer as a theorem about binary digits

The binary expansion of zero is empty. This allows zero summands to
stand for unused places. Drop k low bits to inspect a prefix.
-/

namespace Examples.DigitSums

open WalnutLean

def bits (n : Nat) : Word 1 :=
  if h : n = 0 then [] else bits (n/2) ++ [⟨n%2, Nat.mod_lt _ (by decide)⟩]
termination_by n
decreasing_by omega

theorem push (n b : Nat) (hb : b < 2) (hn : 2*n+b ≠ 0) :
    bits (2*n+b) = bits n ++ [⟨b, hb⟩] := by
  rw [bits, dif_neg hn, show (2*n+b)/2 = n by omega]
  congr 2
  exact Fin.ext (by simp; omega)

private theorem col_value (a : Col 1) : digit a 0 = a.val := by
  have : ∀ c : Col 1, digit c 0 = c.val := by decide
  exact this a

theorem value (n : Nat) : values (bits n) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; rw [bits]; simp
    rw [bits, dif_neg h, values_snoc, ih _ (by omega), col_value]
    simp
    omega

/-- Number of ones minus number of zeros, ignoring leading zeros. -/
def excess (n : Nat) : Int :=
  ((bits n).count 1 : Int) - ((bits n).count 0 : Int)

def delta (b : Nat) : Int := if b = 0 then -1 else 1

@[simp] theorem excess_zero : excess 0 = 0 := by decide +kernel

theorem excess_push (n b : Nat) (hb : b < 2) (hn : 2*n+b ≠ 0) :
    excess (2*n+b) = excess n + delta b := by
  unfold excess
  rw [push _ _ hb hn]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    simp [List.count_append, delta, show (⟨0, by decide⟩ : Col 1) = 0 from rfl,
      show (⟨1, by decide⟩ : Col 1) = 1 from rfl] <;> omega

/-- A state invariant may refer to the number represented so far. -/
theorem invariant (A : Binary) (P : Nat → Nat → Prop) (base : P 0 A.start)
    (step : ∀ n q b, b < 2 → 2*n+b ≠ 0 → P n q → P (2*n+b) (A.step q b)) (n : Nat) :
    P n (A.state n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; rw [Binary.state_zero]; exact base
    rw [Binary.state, dif_neg h]
    have t := step (n/2) _ (n%2) (by omega) (by omega) (ih _ (by omega))
    rwa [show 2*(n/2)+n%2 = n by omega] at t

/-- A lower bound for a signed digit count on every live state.
    The dead state can never lead to an accepting state. -/
theorem lower (A : Binary) (k dead : Nat) (p : Nat → Int) (sign least : Int)
    (base : A.start = 0 ∧ 0 < k ∧ p 0 = 0)
    (step : ∀ i : Fin k, ∀ b : Fin 2, i.val ≠ 0 ∨ b.val ≠ 0 →
      let j := A.step i b
      j < k ∧ j ≠ 0 ∧ (j ≠ dead → i.val ≠ dead ∧ p j ≤ p i + sign * delta b))
    (out : ∀ i : Fin k, A.output i = 1 →
      i.val ≠ dead ∧ (i.val ≠ 0 → least ≤ p i))
    {n : Nat} (yes : A.get n = 1) : n = 0 ∨ least ≤ sign * excess n := by
  let P (m q : Nat) := q < k ∧ (m ≠ 0 → q ≠ 0) ∧ (q ≠ dead → p q ≤ sign * excess m)
  have h : P n (A.state n) := by
    apply invariant
    · simp [P, base.1, base.2.1, base.2.2]
    · rintro m q b hb hm ⟨hq, hn, hx⟩
      have tr := step ⟨q, hq⟩ ⟨b, hb⟩ (by simp; omega)
      refine ⟨tr.1, fun _ => tr.2.1, fun hd => ?_⟩
      obtain ⟨live, t⟩ := tr.2.2 hd
      rw [excess_push _ _ hb hm, Int.mul_add]
      exact Int.le_trans t (Int.add_le_add_right (hx live) _)
  have t := out ⟨_, h.1⟩ yes
  by_cases hn : n = 0
  · exact .inl hn
  · exact .inr (Int.le_trans (t.2 (h.2.1 hn)) (h.2.2 t.1))

/-- A finite set of exceptions and one state absorbing all larger inputs.
    Checking through 2*k-1 suffices. -/
theorem except (A : Machine 1 Nat) (k sink : Nat) (bad : Nat → Prop)
    (pos : 0 < k) (tail : ∀ n, k ≤ n → ¬bad n)
    (fixed : A.accept sink = true ∧ ∀ a, A.step sink a = sink)
    (small : ∀ i : Fin k, A.accept (A.run (bits i)) = true ↔ ¬bad i)
    (last : ∀ i : Fin k, A.run (bits (k+i.val)) = sink) (n : Nat) :
    A.accepts (bits n) ↔ ¬bad n := by
  have stays (m : Nat) (hm : k ≤ m) : A.run (bits m) = sink := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases h : m < 2*k
      · have e := last ⟨m-k, by omega⟩
        simpa [Nat.add_sub_of_le hm] using e
      rw [bits, dif_neg (by omega), Machine.run_snoc, ih _ (by omega) (by omega), fixed.2]
  by_cases h : n < k
  · exact small ⟨n, h⟩
  · exact iff_of_true (by rw [Machine.accepts, stays _ (by omega), fixed.1]) (tail n (by omega))

end Examples.DigitSums

-- WalnutLean.Projection
/-!
# Checking an existential quantifier

The two inclusions have different certificates. Forwards, every run of the
original machine gives a run on the projected input. Backwards, a cover node
contains a *subset* of possible original states. An accepting projected run must
end at a node that supplies an accepting witness. Smaller subsets often suffice.
-/

namespace WalnutLean.Machine

variable {n : Nat}

/-- An accepting lift of a visible word. Its hidden track may be longer. -/
def image (A : Machine (n+1) Nat) (w : Word n) : Prop :=
  ∃ (u : Word (n+1)) (k : Nat), u.map dropBit = List.replicate k (blank n) ++ w ∧ A.accepts u

theorem Recognizes.image_iff {A : Machine (n+1) Nat} {P : Env (n+1) → Prop}
    (h : A.Recognizes P) (w : Word n) :
    A.image w ↔ ∃ x, P (extend x (values w)) := by
  constructor
  · rintro ⟨u, k, hu, ha⟩
    exact ⟨values u 0, values_extend hu ▸ (h u).mp ha⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, k, hu, hk⟩ := lift_number w x
    exact ⟨u, k, hk, (h u).mpr (by rwa [values_extend hk, hu])⟩

/-- Forward inclusion. Forget track zero, then compare both runs. -/
def forward (A : Machine (n+1) Nat) (B : Machine n Nat) (g : Cover (n+1) (Nat × Nat)) :=
  (B.step B.start (blank n) == B.start) &&
    A.compare (B.pre dropBit) g (fun x y => !x || y)

theorem forward_sound {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Cover (n+1) (Nat × Nat)} (checked : A.forward B g = true)
    {w : Word n} : A.image w → B.accepts w := by
  rintro ⟨u, k, hk, hu⟩
  rw [forward, Bool.and_eq_true, beq_iff_eq] at checked
  have he := compare_sound checked.2 u
  rw [run_pre, hk, B.run_pad checked.1] at he
  unfold accepts at hu
  rw [hu] at he
  exact he

/-- Bit set of the possible successors for a visible column. -/
def successors (A : Machine (n+1) Nat) (a : Col n) : List Nat → Nat
  | [] => 0
  | q :: qs =>
      (1 <<< A.step q (pushBit a false)) |||
      (1 <<< A.step q (pushBit a true)) |||
      successors A a qs

theorem successors_spec (A : Machine (n+1) Nat) (a : Col n) (qs : List Nat) (t : Nat)
    (h : (A.successors a qs).testBit t = true) :
    ∃ q ∈ qs, ∃ b, A.step q (pushBit a b) = t := by
  induction qs with
  | nil => simp [successors] at h
  | cons q qs ih =>
    simp only [successors, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with (hf|ht)|hr
    · exact ⟨q, by simp, false, hf⟩
    · exact ⟨q, by simp, true, ht⟩
    · obtain ⟨s, hs, hsb⟩ := ih hr
      exact ⟨s, by simp [hs], hsb⟩

abbrev Lower (n : Nat) := Cover n (Nat × List Nat)

/-- Each root state has an explicit path of hidden digits over visible zeros. -/
def hidden (n : Nat) (path : List Bool) : Word (n+1) :=
  path.map (pushBit (blank n))

theorem hidden_drop (path : List Bool) :
    (hidden n path).map dropBit = List.replicate path.length (blank n) := by
  induction path with
  | nil => rfl
  | cons b t ih => simpa [hidden, List.replicate_succ] using ih

def backward (A : Machine (n+1) Nat) (B : Machine n Nat)
    (g : Lower n) (paths : List (List Bool)) :=
  decide (g.label 0 = (B.start, paths.map fun p => A.run (hidden n p))) &&
  g.check (fun s => !B.accept s.1 || s.2.any A.accept)
    (fun s a t => B.step s.1 a == t.1 &&
      t.2.all (A.successors a s.2).testBit)

/-- The lift invariant only requires one path per listed hidden state.
    No consistency of witness choices between different input words is needed. -/
def Lifts (A : Machine (n+1) Nat) (w : Word n) (q : Nat) : Prop :=
  ∃ (u : Word (n+1)) (k : Nat), u.map dropBit = List.replicate k (blank n) ++ w ∧ A.run u = q

theorem backward_sound {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Lower n} {paths : List (List Bool)} (checked : A.backward B g paths = true)
    {w : Word n} (hw : B.accepts w) : A.image w := by
  rw [backward, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨s, ⟨he, hs⟩, ok⟩ := Cover.induct checked.2
    (fun u s => B.run u = s.1 ∧ ∀ q ∈ s.2, A.Lifts u q)
    (by
      rw [checked.1]
      refine ⟨rfl, ?_⟩
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨hidden n p, p.length, by simp [hidden_drop], rfl⟩)
    (by
      intro u s a t hp ht
      rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
      refine ⟨by rw [run_snoc, hp.1, ht.1], ?_⟩
      intro q hq
      obtain ⟨r, hr, b, hb⟩ := successors_spec A a s.2 q (ht.2 q hq)
      obtain ⟨v, k, hv, he⟩ := hp.2 r hr
      exact ⟨v ++ [pushBit a b], k, by simp [hv], by rw [run_snoc, he, hb]⟩) w
  unfold accepts at hw
  rw [← he, hw] at ok
  obtain ⟨q, hq, ha⟩ := List.any_eq_true.mp (show s.2.any A.accept = true from ok)
  obtain ⟨u, k, hu, he⟩ := hs q hq
  exact ⟨u, k, hu, by rwa [accepts, he]⟩

theorem Recognizes.project {A : Machine (n+1) Nat} {P : Env (n+1) → Prop}
    (h : A.Recognizes P) (B : Machine n Nat)
    (up : Cover (n+1) (Nat × Nat)) (lo : Lower n) (paths : List (List Bool))
    (hu : A.forward B up = true) (hl : A.backward B lo paths = true) :
    B.Recognizes (fun v => ∃ x, P (extend x v)) := by
  intro w
  exact (Iff.intro (backward_sound hl) (forward_sound hu)).trans (h.image_iff w)

end WalnutLean.Machine

-- WalnutLean.Tables
/-!
# Compact data for replay

A block of bits is just a natural number. Slot 0 is least significant. A
malformed table still denotes a mathematical machine, so every use must be
connected to a specification by a proof.
-/

namespace WalnutLean

/-- A total lookup table of unsigned integers of a common bit width. -/
structure Packed where
  bits : Nat
  data : Nat

def Packed.get (p : Packed) (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight p.data (Nat.mul p.bits i)) (Nat.shiftLeft 1 p.bits)

def Packed.step (p : Packed) (n : Nat) (s : Nat) (a : Col n) :=
  p.get (Nat.add (Nat.mul s (Nat.pow 2 n)) a.val)

/-- The outputs are a bit set indexed by states. The start state is zero. -/
def table (n : Nat) (outputs : Nat) (edges : Packed) : Machine n Nat :=
  ⟨0, edges.step n, outputs.testBit⟩

def pairCover (n size : Nat) (left right edges : Packed) : Cover n (Nat × Nat) :=
  ⟨size, fun i => (left.get i, right.get i), edges.step n⟩

/-- Concatenated member lists, bounded by offsets in the index. -/
def lowerCover (n size : Nat) (visible offsets members edges : Packed) : Machine.Lower n :=
  ⟨size, fun i =>
    let j := offsets.get i
    (visible.get i, (List.range (offsets.get (i+1) - j)).map fun t => members.get (j+t)),
    edges.step n⟩

def constant (n : Nat) (b : Bool) : Machine n Nat :=
  ⟨0, fun _ _ => 0, fun _ => b⟩

theorem ofTrue {n : Nat} {P : Env n → Prop}
    (h : (constant n true).Recognizes P) : ∀ v, P v :=
  h.all fun _ => rfl

theorem ofFalse {n : Nat} {P : Env n → Prop}
    (h : (constant n false).Recognizes P) : ∀ v, ¬ P v :=
  h.none fun _ => Bool.false_ne_true

end WalnutLean

namespace WalnutLean

def tripleCover (n size : Nat) (left right out edges : Packed) :
    Cover n ((Nat × Nat) × Nat) :=
  ⟨size, fun i => ((left.get i, right.get i), out.get i), edges.step n⟩

end WalnutLean

-- WalnutLean.Linear
/-!
# Comparison of integer linear forms

After reading a prefix, the signed dot product is doubled and the new column
is added. Once its magnitude is large enough, no suffix can affect the sign.
This gives a small reference machine for equalities and inequalities.
-/

namespace WalnutLean

variable {n : Nat}
abbrev Terms (n : Nat) := List (Fin n × Int)

namespace Terms

def dot (x : Env n) : Terms n → Int
  | [] => 0
  | (i, c) :: ts => c * (x i : Int) + dot x ts

def bound : Terms n → Nat
  | [] => 0
  | (_, c) :: ts => c.natAbs + bound ts

theorem digit_bound (a : Col n) (ts : Terms n) :
    -(bound ts : Int) ≤ dot (digit a) ts ∧ dot (digit a) ts ≤ (bound ts : Int) := by
  induction ts with
  | nil => simp [dot, bound]
  | cons p ts ih =>
    rcases p with ⟨i, c⟩
    have hd : digit a i = 0 ∨ digit a i = 1 := by have := digit_lt a i; omega
    rcases hd with h|h <;> simp only [bound, dot, h, Int.natCast_add] <;> omega

theorem dot_snoc (w : Word n) (a : Col n) (ts : Terms n) :
    dot (values (w ++ [a])) ts = 2 * dot (values w) ts + dot (digit a) ts := by
  induction ts with
  | nil => simp [dot]
  | cons p ts ih =>
    rcases p with ⟨i, c⟩
    simp only [dot, ih, values_snoc, Int.natCast_add, Int.natCast_mul]
    rw [Int.mul_add c, Int.mul_left_comm c, Int.mul_add 2]
    omega

theorem dot_nil (ts : Terms n) : dot (values []) ts = 0 := by
  induction ts with
  | nil => rfl
  | cons p ts ih => cases p; simp [dot, ih]

end Terms

namespace Linear

inductive Test where
  | eq | lt | le

def test (op : Test) (x : Int) : Bool :=
  match op with
  | .eq => decide (x = 0)
  | .lt => decide (x < 0)
  | .le => decide (x ≤ 0)

def radius (ts : Terms n) (c : Int) : Int :=
  ((Terms.bound ts : Int) + c.natAbs + 1)

def clip (r x : Int) := max (-r) (min x r)

def encode (r x : Int) : Nat := (clip r x + r).toNat

private theorem decode_encode {r : Int} (_hr : 0 < r) (x : Int) :
    (encode r x : Int) - r = clip r x := by
  unfold encode clip
  omega

private theorem clip_step {r d : Int} (hr : 0 < r) (hd : -r ≤ d ∧ d ≤ r) (x : Int) :
    clip r (2 * clip r x + d) = clip r (2 * x + d) := by
  unfold clip
  omega

/-- The constant is added once, at acceptance. -/
def machine (op : Test) (ts : Terms n) (c : Int) : Machine n Nat :=
  let r := radius ts c
  { start := encode r 0
    step := fun q a => encode r (2 * ((q : Int) - r) + Terms.dot (digit a) ts)
    accept := fun q => test op ((q : Int) - r + c) }

theorem run (op : Test) (ts : Terms n) (c : Int) (w : Word n) :
    (machine op ts c).run w = encode (radius ts c) (Terms.dot (values w) ts) := by
  induction w using snocInduction with
  | nil => rw [Terms.dot_nil]; rfl
  | snoc u a ih =>
    have hr : 0 < radius ts c := by unfold radius; omega
    have hd : -(radius ts c) ≤ Terms.dot (digit a) ts ∧ Terms.dot (digit a) ts ≤ radius ts c := by
      have := Terms.digit_bound a ts
      unfold radius
      omega
    rw [Machine.run_snoc, ih, Terms.dot_snoc]
    simp only [machine, decode_encode hr]
    unfold encode
    rw [clip_step hr hd]

theorem recognizes (op : Test) (ts : Terms n) (c : Int) :
    (machine op ts c).Recognizes (fun v => test op (Terms.dot v ts + c) = true) := by
  intro w
  have hr : 0 < radius ts c := by unfold radius; omega
  unfold Machine.accepts
  rw [run]
  simp only [machine, decode_encode hr]
  apply iff_of_eq
  apply congrArg (fun b : Bool => b = true)
  cases op <;> simp only [test] <;> apply decide_eq_decide.mpr <;> unfold clip radius <;> omega

end Linear
end WalnutLean

-- WalnutLean.Numeral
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

-- WalnutLean.Suffix
/-!
# Checking a projection from right to left

The ordinary reverse inclusion certificate remembers possible hidden states
after a prefix. This version reads suffixes. It records two kinds of facts
about a suffix `w`. From a listed state of B, `w` is rejected. From a listed
state of A, some lift of `w` is accepted. Both lists can be incomplete.

At every node we require either rejection from B's start or a lift from A's
start, allowing extra hidden digits over leading visible zeros. Thus there
is no need to reverse or determinize the input automata in the Lean kernel.
-/

namespace WalnutLean

namespace Machine

variable {n : Nat}

abbrev Suffix (n : Nat) := Cover n (List Nat × List Nat)

/-- A suffix label can have hundreds of entries. Form a bit set once
    instead of scanning the whole list for every predecessor. -/
def stateBits : List Nat → Nat
  | [] => 0
  | q :: qs => (1 <<< q) ||| stateBits qs

theorem stateBits_spec {q : Nat} {qs : List Nat} :
    (stateBits qs).testBit q = true ↔ q ∈ qs := by
  induction qs with
  | nil => simp [stateBits]
  | cons t ts ih =>
    simp only [stateBits, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr eq_comm Iff.rfl

def suffix (A : Machine (n+1) Nat) (B : Machine n Nat) (g : Suffix n)
    (paths : List (List Bool)) : Bool :=
  (g.label 0).1.all (fun q => !B.accept q) &&
  (g.label 0).2.all A.accept &&
  g.check (fun s => s.1.contains B.start ||
      paths.any (fun p => s.2.contains (A.run (hidden n p))))
    (fun s a t =>
      t.1.all (fun q => (stateBits s.1).testBit (B.step q a)) &&
      t.2.all (fun q =>
        (stateBits s.2).testBit (A.step q (pushBit a false)) ||
        (stateBits s.2).testBit (A.step q (pushBit a true))))

private def Explains (A : Machine (n+1) Nat) (B : Machine n Nat) (w : Word n)
    (s : List Nat × List Nat) : Prop :=
  (∀ q ∈ s.1, B.accept (w.foldl B.step q) = false) ∧
  (∀ q ∈ s.2, ∃ u : Word (n+1), u.map dropBit = w ∧ A.accept (u.foldl A.step q) = true)

theorem suffix_sound {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Suffix n} {paths : List (List Bool)} (checked : A.suffix B g paths = true)
    {w : Word n} (hw : B.accepts w) : A.image w := by
  rw [suffix, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true] at checked
  obtain ⟨s, hs, ok⟩ := Cover.induct checked.2
    (fun v s => Explains A B v.reverse s)
    (by
      constructor
      · intro q hq
        exact (Bool.not_eq_true' _).mp (checked.1.1 q hq)
      · intro q hq
        exact ⟨[], rfl, checked.1.2 q hq⟩)
    (by
      intro v s a t h step
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at step
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil]
      constructor
      · intro q hq
        exact h.1 _ (stateBits_spec.mp (step.1 q hq))
      · intro q hq
        have choice : ∃ b, A.step q (pushBit a b) ∈ s.2 := by
          rcases Bool.or_eq_true_iff.mp (step.2 q hq) with hf | ht
          · exact ⟨false, stateBits_spec.mp hf⟩
          · exact ⟨true, stateBits_spec.mp ht⟩
        obtain ⟨b, hb⟩ := choice
        obtain ⟨u, hu, he⟩ := h.2 _ hb
        exact ⟨pushBit a b :: u, by simp [hu], he⟩) w.reverse
  rw [List.reverse_reverse] at hs
  rcases Bool.or_eq_true_iff.mp ok with bad | good
  · have reject := hs.1 _ (List.contains_iff_mem.mp bad)
    exact False.elim (Bool.false_ne_true (reject.symm.trans hw))
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp good
    obtain ⟨u, hu, he⟩ := hs.2 _ (List.contains_iff_mem.mp hp)
    refine ⟨hidden n p ++ u, p.length, by simp [hidden_drop, hu], ?_⟩
    unfold accepts run
    rw [List.foldl_append]
    exact he

theorem Recognizes.projectSuffix {A : Machine (n+1) Nat} {P : Env (n+1) → Prop}
    (h : A.Recognizes P) (B : Machine n Nat)
    (up : Cover (n+1) (Nat × Nat)) (lo : Suffix n) (paths : List (List Bool))
    (hu : A.forward B up = true) (hl : A.suffix B lo paths = true) :
    B.Recognizes (fun v => ∃ x, P (extend x v)) := by
  intro w
  exact (Iff.intro (suffix_sound hl) (forward_sound hu)).trans (h.image_iff w)

end Machine

private def block (offsets members : Packed) (i : Nat) : List Nat :=
  let j := offsets.get i
  (List.range (offsets.get (i+1) - j)).map fun t => members.get (j+t)

def suffixCover (n size : Nat) (badOffsets badStates goodOffsets goodStates edges : Packed) :
    Machine.Suffix n :=
  ⟨size, fun i => (block badOffsets badStates i, block goodOffsets goodStates i), edges.step n⟩

end WalnutLean

-- WalnutLean.Pair
/-!
# Running a two-track machine directly on natural numbers

This gives a convenient induction principle for interpreting the *answer*
automaton to an open query. In particular, a mathematician can read off a
closed form from its graph and prove it independently of the generator.
-/

namespace WalnutLean

/-- One column of a two-track word, in track order. -/
def pairCol (a b : Bool) : Col 2 := pushBit (pushBit (blank 0) b) a

/-- Low bit of a natural number. -/
def low (n : Nat) := decide (n % 2 = 1)

theorem low_split (n : Nat) : 2 * (n / 2) + (low n).toNat = n := by
  unfold low
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

@[simp] theorem low_append (n : Nat) (b : Bool) : low (2*n + b.toNat) = b := by
  unfold low
  cases b <;> simp <;> omega

theorem pairCol_eta (c : Col 2) :
    pairCol (c.val.testBit 0) (c.val.testBit 1) = c := by
  have : ∀ d : Fin 4, pairCol (d.val.testBit 0) (d.val.testBit 1) = d := by decide
  apply this

namespace Machine

variable {Q : Type}

def pairState (A : Machine 2 Q) (x y : Nat) : Q :=
  if h : x = 0 ∧ y = 0 then A.start
  else A.step (A.pairState (x/2) (y/2)) (pairCol (low x) (low y))
termination_by x + y
decreasing_by omega

theorem pair_zero (A : Machine 2 Q) : A.pairState 0 0 = A.start := by
  rw [pairState, dif_pos (by simp)]

variable {A : Machine 2 Q}

theorem pair_append (pad : A.step A.start (blank _) = A.start)
    (x y : Nat) (a b : Bool) :
    A.pairState (2*x + a.toNat) (2*y + b.toNat) =
      A.step (A.pairState x y) (pairCol a b) := by
  by_cases h : 2*x + a.toNat = 0 ∧ 2*y + b.toNat = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : x = 0 ∧ y = 0 ∧ a = false ∧ b = false := by
      cases a <;> cases b <;> simp at * <;> omega
    rw [h.1, pair_zero]
    exact pad.symm
  rw [pairState, dif_neg h, low_append, low_append,
      show (2*x + a.toNat)/2 = x by cases a <;> simp <;> omega,
      show (2*y + b.toNat)/2 = y by cases b <;> simp <;> omega]

theorem run_eq_pair (pad : A.step A.start (blank _) = A.start) (w : Word 2) :
    A.run w = A.pairState (values w 0) (values w 1) := by
  induction w using snocInduction with
  | nil => simp [pair_zero]
  | snoc w c ih =>
    rw [run_snoc, ih, values_snoc, values_snoc]
    unfold digit
    rw [pair_append pad]
    exact congrArg (A.step _) (pairCol_eta c).symm

theorem Recognizes.pair_iff {P : Nat → Nat → Prop}
    (h : A.Recognizes (fun v => P (v 0) (v 1)))
    (pad : A.step A.start (blank _) = A.start) (x y : Nat) :
    A.accept (A.pairState x y) = true ↔ P x y := by
  obtain ⟨w, hw⟩ := exists_word (extend x (fun _ : Fin 1 => y))
  have he := h w
  rw [accepts, run_eq_pair pad, hw] at he
  exact he

end Machine
end WalnutLean

-- WalnutLean.Replay
/-!
# Helpers for generated proofs

Large finite certificates can be checked in independent pieces to bound
the kernel's working set. Logical equivalences let us expose the original
quantifiers, implications and disjunctions in the public theorem.
-/

namespace WalnutLean

theorem every_intro {n : Nat} {f : Nat → Bool}
    (h : ∀ i, i < n → f i = true) : every n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every, Bool.and_eq_true]
    exact ⟨h _ (by omega), ih (fun i hi => h i (by omega))⟩

/-- Check the rows in the half-open range [start,start+len). -/
def Piece (start len : Nat) (f : Nat → Bool) :=
  every len (fun i => f (i+start))

theorem pieces {n : Nat} {f : Nat → Bool}
    (h : Piece 0 n f = true) : every n f = true := h

theorem Piece.split {s n : Nat} {f : Nat → Bool} (k : Nat)
    (a : Piece s k f = true) (b : Piece (s+k) (n-k) f = true) : Piece s n f = true := by
  apply every_intro
  intro i hi
  by_cases h : i < k
  · exact every_spec a i h
  · have t := every_spec b (i-k) (by omega)
    rw [show i-k+(s+k) = i+s by omega] at t
    exact t

theorem Piece.halve {s n : Nat} {f : Nat → Bool}
    (a : Piece s (n/2) f = true) (b : Piece (s+n/2) (n-n/2) f = true) :
    Piece s n f = true :=
  Piece.split (n/2) a b

namespace Logic

/-- Also available here when checking with the paper's Lean 4.19 toolchain. -/
theorem lt_sub {a b c : Nat} : a < b-c ↔ a+c < b := by omega

theorem all {P : Nat → Prop} : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x :=
  ⟨fun h ⟨x, hn⟩ => hn (h x), fun h x => Classical.byContradiction fun hn => h ⟨x, hn⟩⟩

theorem imp {P Q : Prop} : (P → Q) ↔ ¬ (P ∧ ¬ Q) :=
  ⟨fun h ⟨a, b⟩ => b (h a), fun h a => Classical.byContradiction fun b => h ⟨a, b⟩⟩

theorem disj {P Q : Prop} : (P ∨ Q) ↔ ¬ (¬ P ∧ ¬ Q) := by
  constructor
  · exact fun h ⟨x, y⟩ => h.elim x y
  · intro h
    by_cases x : P
    · exact .inl x
    · exact .inr (Classical.byContradiction fun y => h ⟨x, y⟩)

end Logic

/-- Use a proof of the normalized predicate to prove the original query.
The remaining goal is an equivalence. This includes removing the auxiliary
variables for expressions such as `H8[u+n]` and restoring the quantifiers. -/
scoped macro "walnut_query " h:term : tactic =>
  `(tactic| (
    refine Iff.mp ?_ ($h)
    simp only [exists_eq_left, Logic.all, Logic.imp, Logic.disj,
      Classical.not_not, ne_eq, Logic.lt_sub]))

end WalnutLean

-- WalnutLean


-- WalnutLean.Letter
/-! Single-track output tests such as T[x] = @0 in Walnut. -/

namespace WalnutLean.Binary

variable {n : Nat} {M : Binary}

def letter (M : Binary) (i : Fin n) (k : Nat) : Machine n Nat where
  start := M.start
  step q a := M.step q (digit a i)
  accept q := M.output q == k

theorem letter_run (h : M.Padded) (i : Fin n) (k : Nat) (w : Word n) :
    (M.letter i k).run w = M.state (values w i) := by
  induction w using snocInduction with
  | nil => simp [letter]
  | snoc u a ih =>
    rw [Machine.run_snoc, ih, values_snoc, state_append h _ _ (digit_lt a i)]
    rfl

theorem letter_eq (h : M.Padded) (i : Fin n) (k : Nat) :
    (M.letter i k).Recognizes (fun v => M.get (v i) = k) := by
  intro w
  rw [Machine.accepts, letter_run h]
  simp [letter, get]

end WalnutLean.Binary

-- Examples.SumData
-- Bell, Lidbetter and Shallit, arXiv:1804.07996. See scripts/sumsets.py.

-- https://cs.uwaterloo.ca/~shallit/Papers/thm2.txt
-- Generated by WalnutLean. The proof obligations are checked by the Lean kernel.
-- Query: E x,y,z (n=x+y+z)&(GE[x]=@1)&(GE[y]=@1)&(GE[z]=@1)
namespace Examples.SumData.GE
open WalnutLean


def wordGE : Binary where
  start := 0
  step q b := Packed.get ⟨3, 0x72c6cc688⟩ (2*q+b)
  output := Packed.get ⟨1, 0x35⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordGE_padded : wordGE.Padded := by rfl

-- (z, y, x, n): (n=x+y+z)
def m0 := table 4 0x1 ⟨2, 0xffffffffbfff6bbf166bc116fcc1fffc⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m0_spec : m0.Recognizes (fun v => (v 3 = v 2 + v 1 + v 0)) :=
  by
  have h := (Linear.recognizes (n := 4) .eq [(0, -1), (1, -1), (2, -1), (3, 1)] (0)).transfer m0
    (pairCover 4 11 ⟨4, 0xa9870162345⟩ ⟨2, 0x3fbdfc⟩ ⟨4, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaaa899a9aaa7889899a477878896666666666666666666666666666666604474778100404476666666666666666666565536666666553323221655353322110100432212110⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (x): (GE[x]=@1)
def m1 := table 1 0x1d ⟨3, 0xb6b8cba88⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m1_spec : m1.Recognizes (fun v => (wordGE.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordGE_padded 0 1).transfer m1
    (pairCover 1 6 ⟨3, 0x2c688⟩ ⟨3, 0x23a88⟩ ⟨3, 0x72c6cc688⟩) (by decide +kernel)

-- (z, y, x, n): ((n=x+y+z) & (GE[x]=@1))
def m2 := table 4 0x1241 ⟨4, 0xffffffffffffffffffffffffffffbfffffffabbfffff9aabfffff99afffffff9efffffffdeefbfffcddeabbffccd9aabfffcf99afffffff95fffffff455fbfff2445abbff2249aabfff2f99afffffff9ffffffffffff8fffffff788fffff67785fffffff455f3ffffffff667fffffff62445133ff2240113fff2f001fffffff0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m2_spec : m2.Recognizes (fun v => ((v 3 = v 2 + v 1 + v 0) ∧ (wordGE.get (v 2) = 1))) :=
  (m0_spec.inter (m1_spec.reindex (m := 4) (@Fin.cases 0 (fun _ => Fin 4) 2 (Fin.elim0)))).transfer m2
    (tripleCover 4 24 ⟨2, 0x93926c49bc7c⟩ ⟨3, 0x9246dda9d489151040⟩ ⟨4, 0xedcfba9ff8ff76543ff21ff0⟩ ⟨5, 0x818c66b5ad7c2069b5ad63df094e6d3318f8ca53318cc6c632318c66b5b1318c66b5ad318c66b5adbd2946b5adb5ef49b5adadad794e6da56b68ca53a52956c632a52946b5b1818c6318c67c206818c663df07c2063318f63df0488426b5ad425229b5ada52946b5ada52946b5ad318cc3318f318c6318cc2210994e6d110888ca53108446c632108426b5b1818c6294a57c206714a563df05b9c53318f52d6e48842084214252238421318c6318c6318c6318c6108426b5ad108426b5ad318cc2a94b318c6294aa2210919ce11108800c67318c6294a5318c6294a51084208421108420842110844080031084208420⟩) (by decide +kernel)

-- (y): (GE[y]=@1)
def m3 := table 1 0x1d ⟨3, 0xb6b8cba88⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m3_spec : m3.Recognizes (fun v => (wordGE.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordGE_padded 0 1).transfer m3
    (pairCover 1 6 ⟨3, 0x2c688⟩ ⟨3, 0x23a88⟩ ⟨3, 0x72c6cc688⟩) (by decide +kernel)

-- (z, y, x, n): (((n=x+y+z) & (GE[x]=@1)) & (GE[y]=@1))
def m4 := table 4 0x151512850a1201 ⟨6, 0xdb6db6db6db6db6db6db6db6db6db6db68f6db6db6db68a3db6db6db6862db6db6db6da1db6af6db68f6db6aabdb68a3db6daadb6862db6db6db6da1db67b6db68f6db671edb68a3db6d9cdb6862db6db6db6da1db6db6db6776db6db6db681ddb6db6db67e0db6db6db6d9fdb67b6db6776db671edb66dddb6d9cdb669bdb6db6db6d9adb6db6cf68f6db6db6cb38a3db6db6db2862db6db6db6da1db6db65f68f6db6db65578a3db6db6d95862db6db6db6da1db6db6db65b6db6db6db6656db6db6db6619db6db6db6d98db6db65f65b6db6db6557516db6db6d954d4db6db6db6d93db6db6db6db6d76db6db6db6d35af6cf68f6db4aabcb38a3db6daadb2862db6db6db6da1baf7b6cf68f6dae71ecb38a3db6d9cdb2862db6db6db6da1db6db6c76776db6db6c3181ddb6db6db6db6bf6db6db6db6db6db6db07e0db6db6db6d9fbaf7b6b76776dae71eb2d6dddb6d9cdac69bdb6db6db6d9a9a7af65f68f6da6aab5578a3db6daad95862db6db6db6da1db6a76db65b6db6a29db6656db6db6db6db69f6db6db6db6db6da8db6619db6db6db6d989a79765f65b6da6925557516db6da4d954d4db6db6db6d931c87b65f68f6d8771e5578a3db6d9cd95862db6db6db6da1db6db63f6776db6db62cf81ddb6436db65b6db6390db6656db6db6d8b7e0db6db6db6d9f1c87b61b6776d8771e0c66dddb6d9cd8369bdb6db6db6d9adb6d8edb6619db6db6db6d981c81765f65b6d87085557516db6d82d954d4db6db6db6d93db6db6db6136db6db6db6484db6db6db6452db6db6db6d91db6436db6136db6390db6344db6db63f6136db6db62cf284db6db6db6db6236db6db6db6db6d8edb630ddb6db6db6d8cdb6db6d8b24adb6db6db6d891c81761b6136d870850c6044db6d82d83001db6db6db6d80⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m4_spec : m4.Recognizes (fun v => (((v 3 = v 2 + v 1 + v 0) ∧ (wordGE.get (v 2) = 1)) ∧ (wordGE.get (v 1) = 1))) :=
  (m2_spec.inter (m3_spec.reindex (m := 4) (@Fin.cases 0 (fun _ => Fin 4) 1 (Fin.elim0)))).transfer m4
    (tripleCover 4 96 ⟨4, 0xedcedcedecdecdecdcba9875643210ba9bab8f9a9bab9a976543210878567687845324135f67620104532413ff201ff0⟩ ⟨3, 0x9236ed55144102492492491b76a72a4482036db6ddaad489155aaa2c80aa441208a81040⟩ ⟨6, 0xdb5d36aeadb6db6a76a27da6964db3cb6c76c2fdaeb6c8e2876d96776d996365d65544e07f679d71b6b6d84db6491d8f136db6d90d84db62ca24ed8d308db61c5184db6083076d80⟩ ⟨7, 0xe1cb160e1cb160e1cb167c1cb160e1cb167afa0960e1cb1672f60410e1cb160ee5fc00e1cb160e1cb3f74e8b1674e8b1674e8b169ae8b1674e8b16993609674e8b16973204174e8b16752dfc074e8b1674e8b3f0e1c3870e1c3870e1c3877c1c3870e1c3877af9f070e1c38772f5ebe0408b160408b160408b166c08b160e1c3870ee5cbd0e1c3870e1c3b90408b166ada0960408b1666d60410e1c3060e1c3060e1c3067c1c3060408b1604cdfc00408b160408b3f0e1c3067af9e060e1c30672f5c3c0408081040808104080816c080810e1c3060ee5bb80e1c3060e1c33704080816ad9a01040808166d5934040808104cd8b2040808104080b1b21cb160e1cb16b166e167c1cb16ad62ddc7afa0960f5ad5b72f60410e1cb5a0ee5fc00e1cb160e1cb3f4a1cb160e1cb163c957167c1cb1636796ae7afa0960e6d5ad72f60410e1cb160e1cb160e1cb16501cb160e1cb2b0ee5fc00e1cb160e1cb3f0e1cb164ea1d960e1cb16489d83b4a1cb160e1cb163c95716381cb160e1cb160e917b00e1cb160e1cb2f36796ae32716160e6d5ad226552c0e1cb2b0e454aa0e1cb160e1cb29bee8b1674e8b16bd7ee169ae8b16bb7addc99360967576d5b973204174e8b5a752dfc074e8b1674e8b3fb21c3870e1c387b166c877c1c387ad62c597af9f070f5ab5872f5ebea808b160408b16a552e166c08b1690e8b1674e8b168d217169ae8b160e1cb160e1cb160e1cb160e1cb160e1c3d60ee5cbd0e1c3870e1c3b9a14addc6ada0960542d5b66d60410408b5a04cdfc00408b160408b3fb21c3060e1c306b166b867c1c306ad62ad77af9e060f5a9d572f5c3ca8080810408081a5528816c080810e1c3530ee5bb80e1c3060e1c337a14a7d16ad9a01054274f66d593404080ce04cd8b2040808104080b189196ae993609675115ad973204174e8b2b752dfc074e8b1674e8b3f74e8b1674e8b1674e8b1694e8b1674e8b169329d9674e8b168f2583b90e8b1674e8b168d217168ae8b1674e8b16751d7b074e8b1674e8b2f89196ae871561675115ad850d52c74e8b2b75094aa74e8b1674e8b294a1c3870e1c3873c952877c1c3873678f257af9f070e6cd9e72f5ebe2e08b160408b161c5d7166c08b160e1c3870e1c3870e1c387501c3870e1c39b0ee5cbd0e1c3870e1c3b916396ae6ada096042d5ad66d60410408b2b04cdfc00408b160408b3f4a1c3060e1c3063c94e867c1c3063678d1d7af9e060e6c91a72f5c3c2e0808104080811c5c6816c080810e1c3874ea14070e1c387489d3a80408b160408b160408b164208b164a1c3870e1c3873c95287381c3870e1c3870e912270e1c3870e1c3a40408b164085d960408b162a8183b3678f253270e070e6cd9e2264c9c2e08b160408b161c5d7161808b160e1c3060e1c3060e1c306501c30674e8b1674e8b1674e8b1674e8b160e1c3120ee5bb80e1c3060e1c337163850d6ad9a01042c28a66d5934040808504cd8b2040808104080b10408b1604557b00408b160408b2f0e1c39b0e448990e1c3870e1c39116396ae1231616042d5ad082552c0408b2b04114aa0408b160408b290e1c3064ea13060e1c306489d1a604080810408081040808142080814a1c3060e1c3063c94e86381c3060e1c3060e911230e1c3060e1c32204080814084f8104080812a80a1f3678d1d3270c060e6c91a22648182e0808104080811c5c68118080810e1c3870e1c3870e1c3870e1c3870408b160408b160408b160408b1604080810454994040808104080930e1c3120e447900e1c3060e1c30f163850d1230401042c28a08241880e1c3060e1c3060e1c3060e1c30604080810408081040808104080810408085041000304080810408080⟩) (by decide +kernel)

-- (z): (GE[z]=@1)
def m5 := table 1 0x1d ⟨3, 0xb6b8cba88⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m5_spec : m5.Recognizes (fun v => (wordGE.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordGE_padded 0 1).transfer m5
    (pairCover 1 6 ⟨3, 0x2c688⟩ ⟨3, 0x23a88⟩ ⟨3, 0x72c6cc688⟩) (by decide +kernel)

-- (z, y, x, n): ((((n=x+y+z) & (GE[x]=@1)) & (GE[y]=@1)) & (GE[z]=@1))
def m6 := table 4 0x2cb28ca2462860631430318a1815145114424049012405110200888001 ⟨8, 0xe6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e67be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6cae6e6e6e6e6e6e6c9e6e6e67be6e6e6e6e6e6e67ae6e6e676e6e6e67be6e6e6e6e6e6e67ae6e6e6e6e6e6e679e6e6e6e6e6e6e678e6e6e6e6e6e6e6e6e6e6e677e6e6e6e6e6e6e676e6e6e675e6e6e6e6e6e6e674e6e6e6e6e6e6e6e6e6e6e6e6e6cee6e6e6e6e6e6e6cde67be6e6e6e6e6e6e67ae6e6e6e6e670e67be6e6e6e6e6e6e67ae6e6e6e6e6e6e673e6e6e6e6e6e6e672e6e6e6e6e6e6e6e6e6e6e6e6e671e6e6e6e6e6e6e670e66fe6e6e6e6e6e6e66ee6d4e6e6e6e6e6e6e6d3e6cae6cee6e6e6e6e6c9e6cde67be6e6e6e6e6e6e67ae6ace6e6e6e6e6e6e6abe677e6cee6e6e693e6e6e6e6e6e6e692e6cae671e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6d8e6e6e6e6e6e6e6d77be6e6e6e6e6e6e67ae6e6e6e6e6e6667be6e6e6e6e6e6e67ae6e6e6e6e6e6e669e6e6e6e6e6e6e668e6e6e6e6e6e6e6e6e6e6e6e6e6e667e6e6e6e6e6e6e66665e6e6e6e6e6e6e664e6e6dee6e6e6e6e6e6e6ddcae6e6d8e6e6e6e6c9e6e6d77be6e6e6e6e6e6e67ae6e6c5e6e6e6e6e6e6e6c477e6e6d8e6e6e68ee6e6e6e6e6e6e68dcae6e667e6e6e6e6e6e4e6e6e6e6e6e6e6e3ced8e6e6e6e6e6e6cdd77be6e6e6e6e6e6e67ae6e6e6e6c0e6e6e6e6e6e6e6bf71d8e6e6e6e6e6a7e6e6e6e6e6e6e6a6ce67e6e6e6e676e6cde67be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6e6e6cce6e6e6e6e6e6e6ade679e6e6e6e6e6e6e678e6ace6e6e6e6e6e6e6abe677e6aae6e6e6e6e676e6a9e675e6e6e6e6e6e6e674e6e6e6c9e670e67be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6c8e6e6e6e6e6e6e694e6e6e673e6e6e6e6e6e6e672e693e6e6e6e6e6e6e692e691e671e6e6e6e6e690e670e66fe6e6e6e6e6e6e66ee655e6e6e6e6e6e6e654e677e671e6e6e6e6e676e670e67be6e6e6e6e6e6e67ae6e6e6e6e658e679e6e6e6e6e6e6e678e655e6e6e6e6e6e6e654e677e653e6e6e6e6e65be6e6e673e6e6e6e6e6e6e672e655e6e6e6e6e6e6e654e652e671e6e6e6e6e676e651e675e6e6e6e6e6e6e674e6e6e650e670e66fe6e6e6e6e6e6e66ee6e6e6e6e6e6e66de6e6e6e6e6e6e66ce6e6e6e6e6e6e6e6e6e6e66be6e6e6e6e6e6e65be6e6e65ae6e6e6e6e6e6e659e6e6e6e6e6e6e6e6e6e6e6e6e66ae6e6e6e6e6e6e658e657e6e6e6e6e6e6e656e655e6e6e6e6e6e6e654e652e653e6e6e6e6e650e651e64fe6e6e6e6e6e6e64ee6e6e676e6e6d77be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6e6e6e6d6e6e6e6e6e6e6e6c679e6e6e6e6e6e6e678e6e6c5e6e6e6e6e6e6e6c477e6e6c3e6e6e6e676e6e6c275e6e6e6e6e6e6e674e6e6e6c9e6e6667be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6c7e6e6e6e6e6e6e68fe6e6e669e6e6e6e6e6e6e668e6e68ee6e6e6e6e6e6e68d8ce6e667e6e6e6e68be6e66665e6e6e6e6e6e6e664e6e647e6e6e6e6e6e6e64677e6e667e6e6e6e676e6e6667be6e6e6e6e6e6e67ae6e6e6e6e6e64a79e6e6e6e6e6e6e678e6e647e6e6e6e6e6e6e64677e6e645e6e6e6e64de6e6e669e6e6e6e6e6e6e668e6e647e6e6e6e6e6e6e64644e6e667e6e6e6e676e6e64375e6e6e6e6e6e6e674e6e6e642e6e66665e6e6e6e6e6e6e664e6e6e6e6e6e6e663e6e6e6e6e6e6e662e6e6e6e6e6e6e6e6e6e6e661e6e6e6e6e6e6e64de6e6e64ce6e6e6e6e6e6e64be6e6e6e6e6e6e6e6e6e6e6e6e6e660e6e6e6e6e6e6e64a49e6e6e6e6e6e6e648e6e647e6e6e6e6e6e6e64644e6e645e6e6e6e642e6e64341e6e6e6e6e6e6e640e6e6e6e6e670d77be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6e6e6e6d5e6e6e6e6e6e6e6c173e6e6e6e6e6e6e672e6e6e6e6c0e6e6e6e6e6e6e6bf71bee6e6e6e6e6e670bd6fe6e6e6e6e6e6e66ee6e6e6e6e6cd667be6e6e6e6e6e6e67ae6e6e6e6e6e6e6e6e6e6e6e6e6cbe6e6e6e6e6e6e6a8e669e6e6e6e6e6e6e668e6e6e6e6a7e6e6e6e6e6e6e6a6a567e6e6e6e6e6e6a46665e6e6e6e6e6e6e664e6e6e6e639e6e6e6e6e6e6e6387167e6e6e6e6e6e670667be6e6e6e6e6e6e67ae6e6e6e6e6e63c73e6e6e6e6e6e6e672e6e6e6e639e6e6e6e6e6e6e6387137e6e6e6e6e6e63fe669e6e6e6e6e6e6e668e6e6e6e639e6e6e6e6e6e6e6383667e6e6e6e6e6e670356fe6e6e6e6e6e6e66ee6e6e6e6e6346665e6e6e6e6e6e6e664e6e6e6e6e6e6e65fe6e6e6e6e6e6e65ee6e6e6e6e6e6e6e6e6e6e6e6e65de6e6e6e6e6e6e63fe63ee6e6e6e6e6e6e63de6e6e6e6e6e6e6e6e6e6e6e6e6e65ce6e6e6e6e6e6e63c3be6e6e6e6e6e6e63ae6e6e6e639e6e6e6e6e6e6e6383637e6e6e6e6e6e6343533e6e6e6e6e6e6e632e5d4dee6e4e6e6e6e6d3ddcae3ced8e6e6e6e6c9e6cdd77be6e6e6e6e6e6e67ae1acc5e6e4e6e6e6e6abc477e3ced8e6e6e6e676e6cdd77be6e6e6e6e6e6e67ae6e6e6e6e0e6e6e6e6e6e6e6e2ccd6e6e6e6e6e6e6adc679e6e6e6e6e6e6e678e1acc5e6e0e6e6e6e6abc477dfaac3e6e6e6e676e6a9c275e6e6e6e6e6e6e674db93dee6c0e6e6e6e692ddcabf71d8e6e6e6e6c9e670d77be6e6e6e6e6e6e67ae6e6dae6e6e6e6e6e6e6dcc8e6e6d5e6e6e6e694e6e6c173e6e6e6e6e6e6e672db93dae6c0e6e6e6e692d991bf71bee6e6e6e690e670bd6fe6e6e6e6e6e6e66eb455c5e6c0e6e6e6e654c477bf71d8e6e6e6e676e670d77be6e6e6e6e6e6e67ae6e6e6e6b3e6e6e6e6e6e6e6b86ad6e6e6e6b1e6e6e6e6e6e6e6ba6be6e6d5e6d1d48ee6a7e6e6e6e6d38dcaa6ce67e6e6e6e6c9e6cd667be6e6e6e6e6e6e67ae6d0e6e6e6e6e6e6e6d2e6c7e6cbe6e6e6e6e68fe6a8e669e6e6e6e6e6e6e668d1d08ee6a7e6e6e6e6cf8d8ca6a567e6e6e6e68be6a46665e6e6e6e6e6e6e6649bac47e6a7e6e6e6e6ab4677a6ce67e6e6e6e676e6cd667be6e6e6e6e6e6e67ae6e6e6e69ae6e6e6e6e6e6e69fcc60e6e698e6e6e6e6e6e6e6a1e661e6cbe6e682938ee639e6e6e6e6928dca387167e6e6e6e6c9e670667be6e6e6e6e6e6e67ae6e681e6e6e6e6e6e6e686c8e6e65ce6e67fe6e6e6e6e6e6e688e6c7e65de6e6e6e6e6e6e658c679e6e6e6e6e6e6e678b455c5e6b3e6e6e6e654c477b253c3e6e6e6e676e651c275e6e6e6e6e6e6e674e6e6e65be6e6c173e6e6e6e6e6e6e672b455b1e6c0e6e6e6e654b052bf71bee6e6e6e650e670bd6fe6e6e6e6e6e6e66ee6e6e6e6e6e6e6e6e6e6e6e6e6e6bce6e6e6e6e6e6e6bb6de6e6e6e6e6e6e66ce6e6b1e6e6e6e6e6e6e6ba6be6e6b9e6e6e6e6e6b3e6e6e6e6e6e6e6b86ab7e6e6e6e65be6e6b65ae6e6e6e6e6e6e659e6e6e6e6e658b557e6e6e6e6e6e6e656b455b1e6b3e6e6e6e654b052b253afe6e6e6e650e651ae4fe6e6e6e6e6e6e64ee6e6e6e6e6ad4a79e6e6e6e6e6e6e6789bac47e69ae6e6e6e6ab467799aa45e6e6e6e676e6a94375e6e6e6e6e6e6e674e6e6e64de6a8e669e6e6e6e6e6e6e6689b9847e6a7e6e6e6e6974644a6a567e6e6e6e642e6a46665e6e6e6e6e6e6e664e6e6e6e6e6e6e6e6e6e6e6e6e6a3e6e6e6e6e6e6e6a2e663e6e6e6e6e6e6e662e698e6e6e6e6e6e6e6a1e661e6a0e6e6e6e6e6e69ae6e6e6e6e6e6e69f9e60e6e6e6e64de69de64ce6e6e6e6e6e6e64be6e6e6e6e69c4a49e6e6e6e6e6e6e6489b9847e69ae6e6e6e6974644999645e6e6e6e642e6954341e6e6e6e6e6e6e640e6e6e694e6e63c73e6e6e6e6e6e6e672829381e639e6e6e6e6928091387137e6e6e6e690e670356fe6e6e6e6e6e6e66ee6e6e68fe63fe669e6e6e6e6e6e6e668827f8ee639e6e6e6e67e8d8c383667e6e6e6e68be6346665e6e6e6e6e6e6e664e6e6e6e6e6e6e6e6e6e6e68ae6e6e6e6e6e6e689e6e6e65fe6e6e6e6e6e6e65ee67fe6e6e6e6e6e6e688e687e65de6e6e6e681e6e6e6e6e6e6e68685e6e65ce6e6e6e684e63fe63ee6e6e6e6e6e6e63de6e6e683e6e63c3be6e6e6e6e6e6e63a827f81e639e6e6e6e67e807d383637e6e6e6e67ce6343533e6e6e6e6e6e6e6320e5547e639e6e6e6e6544677387167e6e6e6e676e670667be6e6e6e6e6e6e67ae6e6e6e60de6e6e6e6e6e6e61d6a60e6e6e6e6e6e6584a79e6e6e6e6e6e6e6780e5547e60de6e6e6e65446770c5345e6e6e6e676e6514375e6e6e6e6e6e6e674e6e60be6e6e6e6e6e6e6206be6e65ce6e6e6e65be6e63c73e6e6e6e6e6e6e6720e550be639e6e6e6e6540a52387137e6e6e6e650e670356fe6e6e6e6e6e6e66ee6e6e6e6e6e6236de6e6e6e6e6e6e66ce6e60be6e6e6e6e6e6e6206be6e61fe6e6e6e6e60de6e6e6e6e6e6e61d6a1ce6e608e6e6e6e6e6e6e627e661e65de6e6e6e6e64de63fe669e6e6e6e6e6e6e6680e0847e639e6e6e6e6074644383667e6e6e6e642e6346665e6e6e6e6e6e6e664e6e6e6e6e62ae663e6e6e6e6e6e6e662e608e6e6e6e6e6e6e627e661e626e6e6e6e6e6e60de6e6e6e6e6e6e61d1b60e6e6e6e62ee6e6e65fe6e6e6e6e6e6e65ee608e6e6e6e6e6e6e627e625e65de6e6e6e60be6e6e6e6e6e6e6201ee6e65ce6e6e6e65be6e6165ae6e6e6e6e6e6e659e6e6e6e6e6581257e6e6e6e6e6e6e6560e550be60de6e6e6e6540a520c5309e6e6e6e650e651044fe6e6e6e6e6e6e64ee6e6e64de61ae64ce6e6e6e6e6e6e64be6e6e6e6e6114a49e6e6e6e6e6e6e6480e0847e60de6e6e6e60746440c0645e6e6e6e642e6034341e6e6e6e6e6e6e640e6e6e619e63fe63ee6e6e6e6e6e6e63de6e6e615e6e63c3be6e6e6e6e6e6e63a0e080be639e6e6e6e6070a05383637e6e6e6e602e6343533e6e6e6e6e6e6e632e6e6e6e6e6e6e631e6e6e6e6e6e6e630e6e6e6e6e6e6e6e6e6e6e62fe6e6e6e6e6e6e62ee6e6e62de6e6e6e6e6e6e62ce6e6e6e6e6e6e6e6e6e6e6e6e62be6e6e6e6e6e6e62ae629e6e6e6e6e6e6e628e608e6e6e6e6e6e6e627e625e626e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e624e6e6e6e6e6e6e62322e6e6e6e6e6e6e621e6e60be6e6e6e6e6e6e6201ee6e61fe6e6e6e6e60de6e6e6e6e6e6e61d1b1ce6e6e6e619e61ae618e6e6e6e6e6e6e617e6e6e615e6e61614e6e6e6e6e6e6e613e6e6e6e6e6111210e6e6e6e6e6e6e60f0e080be60de6e6e6e6070a050c0609e6e6e6e602e6030401e6e6e6e6e6e6e600⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m6_spec : m6.Recognizes (fun v => ((((v 3 = v 2 + v 1 + v 0) ∧ (wordGE.get (v 2) = 1)) ∧ (wordGE.get (v 1) = 1)) ∧ (wordGE.get (v 0) = 1))) :=
  (m4_spec.inter (m5_spec.reindex (m := 4) (@Fin.cases 0 (fun _ => Fin 4) 0 (Fin.elim0)))).transfer m6
    (tripleCover 4 330 ⟨6, 0xd74d74d74d74d74d74aeaa689e6964aeaaeaae9cf2c70beeb6ccf2cf2cf18e285982aaeaaeaa279a5929a299e8a68a669e59a4967a249a7966925932cf2cf2c2fbadb31c31bf0c70c6ebedbacb6fc2cbafb6eb2db185d65544df79d71b69244f2ca40e34824c1c51840830408e28638a38628638a38628596175955136586586575955d45a07de75c6da81f81f81e75c79b75244f412d986585535135d65575165535137e07dc69b69e75c79b75c69b68b28938d3081c51840830404524523cb3ca40e40d2114912c92893cb3ca38c34c40e40d1c81461070850c60442362c928938c34c0830010072051841c2143181136d820c0076d80⟩ ⟨3, 0x246ed48902492491bb539249246ed4e49222406db76aa8915555108820808901b6ddaaa24555544220820492492492492492492492491b76aa912080db6dbb5236d5536db6ed48db554db761015489208040202a912410080db6db6db6dba91b55b55a40552241552241aadaaaaaa2c1001012a91049041045401008⟩ ⟨8, 0xe6e5d4d3e6e6d0d2e6d1d0cfdedddadce6dbdad9cac9e6e6c7c8e4e3e0e2e6e1e0dfcecde6e6cbcce6d8d7d5d68f8e8d8c8b9493929190e6e68ae689818685e67fe688e687e68384827f817e807d7ca8a7a6a5a4adacabaaa9e6e6a3e6a29a9f9ee698e6a1e6a0e69c9d9b989a97999695c1c0e6bfbebdc6c5e6c4c3c2bcbbb3b8b7b1bab9e6b5b6b4b1b3e6b0b2afaee67b7ae6e6e6e66968e667e6666564737271e6706f6ee6e65f5e5ce6e6e65de6e6797877e6767574e6e6636260e6e6e661e6e66d6c6a6be6e63c3b3a3fe63e3d39e6383637e6343533324a49484de64c4b47e6464445e6424341405857565b5a5955545253e650514f4ee6313024e6e62be6e6e62fe6e62322212ae629280d1d1b1c2ee62d2c0b201e1fe608e6e6e627e625e626e6e6e6e61112100f15161413191ae618170e080b0de6070a050c0609e6e6e602030401e6e600⟩ ⟨9, 0x40881022040896c22040881022040896ab90408810220408966b80408810220408810b74088902224088a42224088902224088a40b94088902224088a3eb84088902224088902b7040201008040216c08040201008040216ab60402010080402166b50402010080402010b3008880222008896022008880222008895eb9008880222008895ab80088802220088802b70401c10070401d6c070401c10070401d6ab40401c10070401d66b20401c10070401c10b1008080202008096002008080202008095eae008080202008095aac0080802020080802ab040881022928896c220408810229249d6ab90408810220449966b80408810220408810b70408810224f0896c220408810224e2a16ab90408810220429966b80408810220408810b7040881022040893a220408810220408946a70408810220408944aa0408810220408810a90408810224f0893a220408810224e2a134a704088102204298f8a50408810220408810a44088902229788a42224088902229749e40b940889022240c9a3eb84088902224088902b7040201008928216c08040201008924956ab60402010080449166b50402010080402010b30088802227c88960220088802227c49d5eb94088902226b88a42224088902226aaa240b90408a6622040896c220408a6535040896ab90408811340408966b80408810220408810b7040891822040896c22040891496040896ab90408810940408966b80408810220408810b704088102204089162204088102204089229504088102204089209804088102204088109704089182204089162204089149604089109504088109404088d6930408810220408810924088a7a224088a42224088a79354088a40b94088903344088a3eb84088902224088902b7040226608040216c08040226533040216ab60402011320402166b50402010080402010b30088a36220088960220088a3535008895eb940889a2224088a4222408899e964088a40b9040881022040881022a28881022040881022a251e6622928896c220451a65359249d6ab90408811340449966b80408810220408810b78545a66224f0896c220445665354e2a16ab9743d11822928896c22043cd14969249d6ab900888022200c995ab80088802220088802b70401c10079281d6c070401c10079248d6ab40401c1007043e966b20401c10070401c10b10080802027c80960020080802027c3dd5eae00808020200bd95aac0080802020080802ab40889022240a9a3eb84088902224088902b740889022240889ac224088902224088a3ca740889022240889b0aa4088902224088902a94088902226b889ac224088902226aaa1a8a740889022240a99a6a54088902224088902a40402010084f0216c080402010084e2796ab60402010080427166b50402010080402010b30088802223c88960220088802223baa15eb9040201008040213a0804020100804021469d00888022200a995ab80088802220088802b70401c10074f01d6c070401c10074e26d6ab40401c1007041f566b20401c10070401c10b10080802023c80960020080802023b9d95eae0402010080402144a30402010080402010a200888022200888f022008880222008893ea70402010084f0213a080402010084e279349d0088802220088900aa0088802220088802a904020100804270f89a04020100804020107c0088802223c888f0220088802223baa0eaa70401c10070401d3a070401c10070401d4699008080202009cd5aac0080802020080802ab00888022200a98e4a50088802220088802a40401c10070401d44a10401c10070401c10a000808020200808f002008080202008093e740401c10074f01d3a070401c10074e26d349900808020200809007f00808020200808027e0401c1007041f4f87b0401c10070401c107a0080802023c808f0020080802023b9d8ea74008080202009cce471008080202008080270008880334008895ab80088802220088802b70401e66070401d6c070401e65310401d6ab40401c111c0401d66b20401c10070401c10b10080a36020080960020080a3519008095eae008080318008095aac0080802020080802ab4088902944088a3eb84088902224088902b740889022240889a0224088902224088a3a9540889022240889a49840889022240889029740889a22240889a022408899e96408899c95408890294408899a93408890222408890292040211808040216c0804021148c040216ab604020108a0402166b50402010080402010b300888d02200889602200888cc96008895eb904020100804021160804020100804021228b008880294008895ab80088802220088802b70401d18070401d6c070401d14890401d6ab40401c106c0401d66b20401c10070401c10b100808d00200809600200808cc65008095eae04020100804021209104020100804020109000888022200888ce22008880222008891a9504021180804021160804021148c04021108b00888022200888de9800888022200888029704020108a04020d68804020100804020106b00888d02200888ce2200888cc9600888c8950401c10070401d16070401c10070401d2287008080262008095aac0080802020080802ab00888029400888c2930088802220088802920401c10070401d208f0401c10070401c108e00808020200808ce02008080202008091a630401d18070401d16070401d14890401d108700808020200808de6e00808020200808026d0401c106c0401cd66a0401c10070401c106900808d00200808ce0200808cc6500808c86300808026200808c26000808020200808025f0408811340429966b80408810220408810b70408a2422040893a220408a23300408946a70408810220408810228788810220408810220408811170408944aa0408810220408810a98545a10224f0893a22044560d144e2a134a704088111304298f8a50408810220408810a40408810940449966b80408810220408810b704088102278089162204088102277c892295040881022040881022768881022040881022040881022043d52098040881022040881097743d11822730891622043cd1496723c91095040881094043c4d6930408810220408810921796118224f0896c220415d14964e2a16ab90408810940429966b80408810220408810b7040888e22040893a22040888c830408946a704088105b0408944aa0408810220408810a9179605a224f0893a220415c52564e2a134a70408810222588916220408810222521122950408810220417920980408810220408810971796118221608916220415d149613955109504088102204088562204088102204089045404088105304298f8a50408810220408810a404088109404148d693040881022040881092040881022040889e86040881022040881085040881022258885622040881022252109054040888e22040885622040888c83040888854040881022040881022218881022040881022040881022041787c5d04088102204088105c04088105b040886c5a040881022040881059179605a221608856220415c5256139544a54040881053041482e51040881022040881050408890222408890222a48890222408890222a451e7a229788a422240d1a79359749e40b940889033440c9a3eb84088902224088902b7040201008040201008a28201008040201008a25166608928216c08045126533924956ab6008880222008880222a088802220088802220402011320449166b50402010080402010b3a051e36227c889602200d1a35357c49d5eb900888033400c995ab80088802220088802b70401c10070401c1007a281c10070401c1007a250e66079281d6c070450a65319248d6ab4008080202008080202a080802020080802020401c111c043e966b20401c10070401c10b1a04fe36027c809600200cfa35197c3dd5eae00808031800bd95aac0080802020080802ab9c45a7a226b88a422240c5679356aaa240b940889033440a9a3eb84088902224088902b74088a762240889ac224088a75304088a3ca74088902224088902229c889022240889022240889031740889b0aa4088902224088902a99c45a6e226b889ac2240c566d146aaa1a8a740889031340a99a6a54088902224088902a48543e66084f0216c080442a65334e2796ab60402011320427166b50402010080402010b380c5a36223c889602200c5635353baa15eb900888033400a995ab80088802220088802b78542666074f01d6c070441e65314e26d6ab4040222408040213a0804022231204021469d0402010080402010088782010080402010080402011110402144a30402010080402010a20088a1a2200888f0220088a1930008893ea78543e10084f0213a080442a0d084e279349d008880222008880222820880222008880222953d1a2229788a422240bcd9e969749e40b940889029440c9a3eb84088902224088902b740889022296889a0224088902229648a3a9540889022240889022295889022240889022240889022240bd5a498408890222408890297953d1a22294889a02240bcd9e96943c99c9540889029440bc59a93408890222408890292743b51808928216c08043a1148c924956ab604020108a0449166b50402010080402010b36fbd0d0227c889602200bcccc967c49d5eb900888029400c995ab80088802220088802b77439d18079281d6c070439514899248d6ab404020100878021160804020100877bc1228b040201008040201008768201008040201008040201008043bd209104020100804020109000888022275888ce22008880222754891a95743b51808730211608043a1148c72399108b00888022200888022271088022200888022260961a2226b88a42224095d9e966aaa240b940889029440a9a3eb84088902224088902b7408898e2240889ac22408898c834088a3ca740889022265089a02240889022264a123a951790d18084f0216c08040bd148c4e2796ab60408810220408810220408810220408810220401c111c041f566b20401c10070401c10b180c0236023c809600200bfa35193b9d95eae008080318009cd5aac0080802020080802ab0088803170088900aa0088802220088802a904020110604270f89a04020100804020107c80c59fe223c888f02200c55fb143baa0eaa700888031300a98e4a50088802220088802a40401e24070401d3a070401e23100401d46990401c10070401c10078781c10070401c10070401c110e0401d44a10401c10070401c10a00080a1a0200808f0020080a190b008093e748542610074f01d3a070441e0d054e26d349900808020200808020282008020200808020200808030300809007f00808020200808027e0401c1102041f4f87b0401c10070401c107a80c01fe023c808f00200bf9fafc3b9d8ea740080802fb009cce4710080802020080802700401c106c043e966b20401c10070401c10b16fb78d0027c809600200b70cc657c3dd5eae00808026200bd95aac0080802020080802ab00888022200bd4de9800888022200888029704020108a04390d68804020100804020106b6fbd0d0226e888ce2200bcccc966dbc8c89500888029400bc4c2930088802220088802920401c10077801d16070401c100777bb922870401c10070401c10077681c10070401c10070401c1007043b1208f0401c10070401c108e00808020275808ce02008080202753a51a637439d18077301d16070439514897238d108700808020200808020271008020200808020200808020200b84de6e00808020200808026d0401c106c04380d66a0401c10070401c10696fb78d0026e808ce0200b70cc656db68c86300808026200b64c26000808020200808025f40889025b40889b0aa4088902224088902a96096180226b889ac224095d7a566aaa1a8a740889025340a99a6a54088902224088902a440889022240979a49840889022240889029760961a2225f889a0224095d9e965e1559c95408890294409499a93408890222408890292408890222408897c22408890222408899854408890222408899686408890222408890285408890222650897c2240889022264a119054408898e22408897c22408898c83408898a5440889022240889022262089022240889022240889022240979865d40889022240889025c40889025b40889845a4088902224088902596096180225f8897c224095d7a565e155765440889025340949745140889022240889025004020108a0427166b50402010080402010b30a160d0223c88960220095ccc963baa15eb900888029400a995ab80088802220088802b7178b918074f01d6c07040a914894e26d6ab4040208e08040213a08040208c4704021469d0402010460402144a30402010080402010a200888662200888f022008886483008893ea71790c5a084f0213a08040bc522d4e279349d0402010082582116080402010082512d228b0402010080412920910402010080402010900088802221d888ce220088802221d2111a951790d1808160211608040bd148c138b1108b04020100804020560804020100804021042b0401c106c041f566b20401c10070401c10b10a04cd0023c80960020083ccc653b9d95eae008080262009cd5aac0080802020080802ab00888025b0088900aa0088802220088802a904020102904270f89a04020100804020107c0a16024223c888f0220095c1c563baa0eaa700888025300a98e4a50088802220088802a40401c8e070401d3a070401c8c450401d46990401c10370401d44a10401c10070401c10a000808660200808f002008086431008093e74178b85a074f01d3a07040a852284e26d349900888022200978de9800888022200888029704020108a0409cd68804020100804020106b0a160d02208888ce220095ccc9606154c89500888029400948c2930088802220088802920401c10072581d16070401c10072512522870401c1007040fd208f0401c10070401c108e0080802021d808ce020080802021d0e51a63178b918071601d1607040a91489138991087040201008040209e8204020100804020104f0088802220088820220088802220088898540402010082582056080402010082512c902b040208e08040205608040208c4704020882b040201008040201008218201008040201008008880222008888486008880222008880285040201008041287c4804020100804020103e0088802221d88820220088802221d2107054040201046040206c440402010080402010360088866220088820220088864830088860541790c5a08160205608040bc522d138b04a2b0088802220088802221188802220088802220401c10070401c56070401c10070401d042440889022240889022240889022240889022200808021d00809007f00808020200808027e0401c1019041f4f87b0401c10070401c107a0a04c24023c808f0020083c1c0d3b9d8ea74008080206009cce47100808020200808027000808020200884de6e00808020200808026d0401c106c04060d66a0401c10070401c10690a04cd00208808ce020083ccc650602cc86300808026200814c26000808020200808025f00888022200978405d00888022200888025c00888025b00888385a0088802220088802590402010290409c2e250402010080402010170a16024220888820220095c1c560615414540088802530094808510088802220088802500401c10070401c9e4e0401c10070401c104d0080802020080820020080802020080898090401c10072581c56070401c10072512490240401c8e070401c56070401c8c450401c88240401c10070401c10072181c10070401c10070080802020080884410080802020080802400401c1007040fc7c3d0401c10070401c103c0080802021d80820020080802021d0e470090401c10370401c6c350401c10070401c1034008086602008082002008086431008086009178b85a071601c5607040a85228138984a2400808020200808020211808020200808020204020100804020100804020100804020100800888022200888022200888022200888022200808020200884401f00808020200808021e00808021d00808381b00808020200808021a0401c1019040602e160401c10070401c10150a04c24020880820020083c1c0d0602c14090080802020080802020080802020080802020401c10070401c10070401c10070401c1007008080206008140803008080202008080200⟩) (by
      unfold Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (y, x, n): (Ez ((((n=x+y+z) & (GE[x]=@1)) & (GE[y]=@1)) & (GE[z]=@1)))
def m7 := table 3 0xab4e59d3966a599a2206d014b680a52b1a818d40e49901a2512a222200049011 ⟨9, 0x8a45229148a45229148a45229148a43629148a45229148a4521f148a45229148a452290c8a45229148a34229148a44a29148a37e290c8a45229148a4519b148a45227148a451e30c88c5229147ec361f147ac52291454b421f148a45229148a451ef147ac52291454b41e91471c5229144a4359b148a45229148a396291471c5229144a3899b145c45229140fb419b145c45229140fb416f145c45229140fad99b148a45229148a30229148a45229148a45179145c45229140fad96f148a45228d48a45228d38a45228848a45228cc8a45228cb8a45228858a45229148a45228878a45228868a45228858a45228848a45228838a45228828a45228818a37228cb8a43628858a42a29148a1f6290c8a1ce28cb8a34228858a45229148a452290b8a42a29148a1f629098a1ce287b8a34228708a37228868a43628858a39a28d48a37e28d38a45229148a36e29148a38228848a37e28cc8a37228cb8a45228858a37a29148a37628878a1ce28868a34228858a32a28d48a1f628d38a1fa28848a1f628cc8a45228d28a45228d18a1ce28718a34228708a32a28c98a1f628c88a451dccb8a4521e858a4520f148a450d90c8a450c4cb8a4519a858a45229148a45229088a4520f148a450d9068a450c46a8a4519a5f8a451dc868a4521e858a451f0d48a451e2d38a45229148a451db148a451e4848a451e2cc8a451dccb8a45228858a451e1148a451de878a450c4868a4519a858a4518cd48a450d8d38a450da848a450d8cc8a45228cf8a45228ce8a450c4608a4519a5f8a4518cc58a450d8c47fc4a27147eb7de30c88b71dccb7ec361e8574c2a2714549f5e30c7a9cddccb54b421e858a45221148a451d70b6bc4a0f144a37cd90c71b70c4cb4a4359a858a43a29148a366290888b71dc867ec361e857fb99f0d47eb7de2d38a4515c808a451ee7974c2a2114549f5cf097a9cd487b54b41e8707a9cddc8654b421e858a266286f8a39628686bc3a0f144a354d90671a3cc46a4a3899a5f71b70c4864a4359a8526c2a0f140f9f4d90c5c1ccc4cb0fb419a858a45205148a450b10b8a45050808a451787926c2a05140f9f497095c1cc2e7b0fb416e708a40629148a16e29088a0c2286f8a302286826c060f140f924d9065c054c46a0fad99a5f8a45229148a45229058a40629148a16e29048a45205148a450b1038a0c228538a302282d8a45050508a451782526c0605140f92497005c0542e470fad96e128a37228868a36e28858a27228848a26e28838a26a28828a45228818a1ce28cb8a45228858a1da29148a1d628878a1ce28868a1ca28858a11228848a10e28838a45228788a45228c78a45228808a45228798a45229148a1ca29148a1fa28428a1f6287c8a45229148a452287f8a452287a8a45228798a1ce287b8a45228708a1da29148a1d628748a10228828a45228818a45228788a45228778a45228468a45228458a1ce28718a1ca28708a11228428a10e28418a102283f8a452283e8a451dc868a451da858a45162848a45160838a4515e828a45228818a450c4cb8a45228858a450cb148a450c8878a450c4868a450c2858a45076848a45074838a45228678a45228c38a452286f8a45228688a45229148a450c3148a450da398a450d86b8a45229148a452286e8a45228698a45228688a450c46a8a452285f8a450cb148a450c8638a4506e828a45228818a45228678a45228668a452283d8a452283c8a450c4608a450c25f8a45076398a45074388a4506e368a45228357e45229147db6ddb147fb81e4847eb7de2cc8a371dccb8a45228857f379e1147eb75de877e371dc867db6dda857d27162847ca6d60838a2695e828a452288174b29f0d4549f5e2d3534522914529c9db148a4515c7a8a451ee798a451ecd28a451d6d17a9cd487154b41e87074b29e6c9549f5cec8749f9e484549f5e2cc8a1cddccb8a4522885551d9e114549d5de87531cddc86529c9da858a45229148a4515b148a451d8788a451d6c7534522914529c947148a4515c808a45228798a45151148a451d47f749f9d042549f5ce7c8a1cd487b8a45228706bb998cd44a37cd8d348c5229144836cc3148a26628698a39628688a39228cf8a36628ce71a3cc4604a3899a5f6bb858cc54a354d8c46bb80da844a37cd8cc8a370c4cb8a45228854ab78cb144a374c88748b70c4864836cc2858a45229148a26229148a36a28678a36628c348c52291448238c3148a266286f8a45228688a24e29148a362286e6bb58da394a354d86b8a23cc46a8a452285f5c1ccc4860fb419a8526b298cd40f9f4d8d38a450507a8a45178798a45176d28a450b0d15c1cc2e710fb416e708a0c228698a30228688a2fe28cf8a16e28ce5c054c4600fad99a5f0cc5229140c1c8c314269f8da840f9f4d8cc8a1ccc4cb8a452288526b296ac90f9f496c88a450b2788a450b0c70cc5229140c1c82d1426ad18cc50f924d8c48a17228678a16e28c30cc5229140c050c3148a45228c28a45228c18a0c2282e8a302282d8a2fe28be8a16e28bd8a45050268a45178258a45176ba8a450b0b95c0542e130fad96e1226ad16ab30f92496b25091162845010d60838a1015e828a45228818a4515c7a8a4515a798a45158788a4515677551d95114549d54e74531cd4871529c946708a45144468a4522845509113e425010d3c418a1013a3f8a452283e46270768445a6c74838a2686e828a45228818a26628698a26228688a25e28678a25a28664aa4ccb144a248c86348a3cc46048238c25f8a236283d8a452283c46228763945a2474388a2206e368a4522835101d8cb140f9d4c8870c9ccc4860c1c8c2850591076840510c74838a1006e828a45228818a45050808a45228798a4503d148a4509e7f269f898420f9f4967c8a1cc2e7b8a45228708a450507a8a4504e798a45048788a4504677101d83d140f9d43a740c9cc2e710c1c82c708a0c2286f8a45228688a07229148a14a286e26928da390f924d86b8a054c46a8a452285f8a0c228698a0be28688a0b228678a0ae286610070cb140f86cc8630c854c4600c050c25f8a45228348a452285e8a452285d8a45228548a45229148a0be29148a172282a8a16e285a8a45229148a4504f148a450b2228a450b0570cc5229140c0502d148a45229148a45228568a45228558a45228548a0c228538a452282d8a07229148a14a28518a45050508a45228258a4503d148a4509e4e2692898050f92496488a0542e478a45228128a4501c468a45228450591012420510c10418a100063f8a452283e8a046283d8a452283c0581c76390501874388a0086e368a45228358a45228348a45228338a45228328a45228318a0c2282e8a0be282d8a0b2282a8a0ae28298a45050268a4504e258a45048228a4504621100703d140f86c3a1a0c8542e130c0502c128a04628108a452280f8a4501c0d8a452280c0581c12050501810048a00806018a4522800⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m7_spec : m7.Recognizes (fun v => (∃ x_z : Nat, ((((v 2 = v 1 + v 0 + x_z) ∧ (wordGE.get (v 1) = 1)) ∧ (wordGE.get (v 0) = 1)) ∧ (wordGE.get (x_z) = 1)))) :=
  m6_spec.project m7
    (pairCover 4 691 ⟨8, 0xdee4dae0d8d5d6c0bec5c3bcb7b9b1b3afe6e6d4cacee6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6c9dec894da939190dacde4ccade0acaaa9e07b7ad87372d5717978d677706f6ec0be767574c5c36d6cbc6a6b585756b3b75b5a59b1b955525350514f4eb1b3afe5d4e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6d1d4d3e6e6d0d2e6e6e6d1d0e6cf8fdeddca89dadcc884db93dad991e6e6e6e68e8dcac9e6e6c7e6e686c8e6e6e6e6a8e4e3cea2e0e2cc9de1ace0dfaae6e6e6e6a7a6cecde6e6cbe6e69fcce6e6e6e668d8d77b5ed562d6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e68fe68ee68d8ce68b94829381928091908ae6e6e6e6e6e689e681e686857f8887e6e6e6e6e683e684e6827f81e6e67e807de67ca8e6a7e6a6a5e6a4ad9bac9aab99aaa9a3e6e6e6e6e6e6a2e69ae69f9e98a1a0e6e6e6e6e69ce69de69b989ae6e6979996e695c1733f3dc0bf71bebd6fc6794d4bc5c477c3c27530bcbb6d2a28b3b86ab72e2cb1ba6bb9b557b65a191a17b455b1b3b052b253afae4f67667b7ae6e6e65ce6e6e6e6e6e660e6e6e6e6e6e6e6e6e6e6e6e6e6e66968e667e6e66665e6643c73723938713770356f6ee6e6e6e6e65f5ee65ce65de6e6e6e64a79784746774576437574e6e6e6e6e66362e660e661e6e6e6e624236d6c1d6a1c206b1fe6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e63c3be63a3f3ee63d39e6e6383637e6e6e6343533e632e64a49e6484d4ce64b47e6e6464445e6e6e6424341e640581257565b165a590e550b0d540a520c53095051044f4e3130e624e62be6e6e6e62fe6e6e6e6e6e6e6e6e6e6e6e62322e6212a29e6280de6e61d1b1ce62e2de62c0be6e6201e1fe608272526e6e6e6e6e6e6e6e6e6e6111210e60fe6e6151614e613e6191a18e6e6170e080be60de6e6e6070a050c0609e6e6e602e6030401e6e600⟩ ⟨9, 0x44a270e88432110b83c1a150982c0e090181402251388c361f0e88432110b83c1a150982c0e091186c3e030280399cce572391c6e270b85f0f87bbd9ecf57a3cde6d469b4d9ece67335a4d168b418cc56231988ca64b2194c86130582bc602ed74b95dae57ebe5eafd7ab85b2dd68b559ac968b5593fdfeff73395c8e371385f0f77b3d5e8f36a34d9ece66b49a2d07f3f9fafe7ebf1f6fc7dbe9f4fa7cbe5c0e06fb7db4da6cb65acd76bb59aad57037db4d96f375badc6f375b6dc6db61b0d76b355b0f2793c5e2ec763add6e874ba5d0e773bc9e2ec75bc1deef773c1deed773b5d4ea74ba1ceea6633196cb61b0d8ec76331588ca64b2184c15e30176ba5cafd7cbd5c2d96ecc65b0d8eb45aacd649c4da71389b4da6934994aa552694492491e984ca612a934a2492e964ba5d2c9648a411c9147a411c8d46a31148946231148a45a2d12894422162b058ac560b057abd5caa552a152a753a915aae56aa950a953ab156ac562ad56a652a8d4ca452a8d44a250a7d3ca150a7d3ea0502793c9d4e9bcde6d359b4d86c359a8d480401f8f87e3e9f4f87b3d978bc5d2e964ae592c160ae5c2d170b65b2d140a05329928984826934944c24924964b2411c8e87432190a8743214dc6f369b0d66e351fd007e3e9f0fe7b2f174b2582b970b65a4220d088341a09048240a04d26934194c86431988c0602f9a4d0653218cce6633998cc6131180c25f3d1e8f2763a9d4e873389c4e07a3c9d8ea743c1dcf0773b9c8e671391c0ac552a9509e4f27148a4512b140a64d25130924b24154a84f27148a2471e8f47a3c1e0ec723a1c0ec76391d0e870381b0dc6e361b0d46a46231188a4522108864122110844321904823f201007e3f1f0f8502613094602e170b440200e0783e1b0d8743a1a0a85c2613090d06634198cc4e281309c4a2f180b85e2d100703c1f0d8743432190c8623112088462112090442311884422c150ac522c160a8562b148a432180a05832150b84c30140b0481a0e070341a0c060402211080401e0f0581c120503020080b0581c0e0904814140a0301810080201002020100c060100c500000⟩ ⟨10, 0x8020080200802008020080200802a3a9d008020080200802008020080200802a3e9e00802008020080200802008020080200802008028de720080200802008020080200802008028d26e0080200802a429f0080200802008028be31a3e9ea3a9d00802912850080200802008026adb4a3e9e8de72008028fa7c0080200802008025e1818d26ea3a9d00802008020080200802008020080291a880080200802912850080200802008026adb490e848de72008020080200802008020080200802008029027f008028fa7c0080200802008025e1818d26e8f67b0080272e54008020080200802160758d26e8de720080272e540080200802008021607572a538de720080272e54008020080200802160758d26e726520080200802008020080200802008020080274e6000802008020080200802008020080274a5f008020080272e540080200802008021607572a537265200802008020080200802008020080200802a3a8e008020080200802008020080200802a3e8f008020080200802008020080200802008020080200802aba9a0080200802ac6a000802008020080280a01aba9a00802acaa100802008020080288e2200802aba9a0080200802008020080200802008028de370080200802008020080200802008028d2340080200802a42900080200802008028be2fa3e8fa3a8e00802912440080200802008026adaba3e8f8de37008028fa3e0080200802008025e1788d234a3a8e00802008020080200802008020080291a460080200802912440080200802008026adab90e438de370080200802008020080200802008020080290240008028fa3e0080200802008025e1788d2348f63d0080272dcb008020080200802160588d2348de370080272dcb00802008020080216058729ca8de370080272dcb008020080200802160588d234725c90080200802008020080200802008020080200802a6a9a0080200802a82a00080200802008027d5f5a6a9a00802a86a100802008020080285a1600802a6a9a00802008020080200802008020080274dd3008020080200802008020080200802749d2008020080272dcb00802008020080216058729ca725c90080200802008027adef785e00080200802a3a8e4792100802008027adeb71dc70080200802a3a9d4791e0080200802aae9700802008020080255554aba9a008020080239cf6785e000802008028de3747921008020080239ce771dc700802008028de724791e00802008020080200802008020080200802ab6990080200802aae9700802008020080255554aaa96008020080239cf65495100802008028de37390f3008020080239ce745d1700802008028de72390e4008028321000802785e000802a3e8f0080247921008028320c0080271dc700802a3e9e008024791e00802aa69500802008020080252d4a00802aba9a00802334dc00802785e0008028d234008024792100802334cd0080271dc7008028d26e008024791e00802008020080200802008020080200802ab29800802aa69500802008020080252d4a00802aa29400802334dc0080252147008028d23400802328d900802334cd0080244110008028d26e00802328ca92a49acaa1ac6a0008028be3188e2280a01aba9aa4290832107adef785e08be2fa3e8fa3a8e47921a429f8320c7adeb71dc78be31a3e9ea3a9d4791e8721bacaa1aae97008026adb488e2255554aba9a912448321039cf6785e06adaba3e8f8de3747921912858320c39ce771dc76adb4a3e9e8de724791e00802ac29c00802008020080287e1e00802ab6997edfaaa695ac6a0008025e18152d4a80a01aba9a8fa3e334dc7adef785e05e1788d234a3a8e479218fa7c334cd7adeb71dc75e1818d26ea3a9d4791e0080200802abe9b0080200802008027f9fdab298008026bdb800802569590080291a46008023c4fb8721bac29caae97008026adb48661855554aaa969124467db139cf6549516adab90e438de37390f3008026bdaf008024711c0080291a88008023c4f19128567d9f39ce745d176adb490e848de72390e400802008025f1855414f00802008029024035ce17edfaaa695abe9b008025e18152d4a7e1f7aa2948fa3e334dc5b17e521475e1788d2348f63d328d900802008025f17c4551500802008029027f35cd78fa7c334cd5b16c441105e1818d26e8f67b328ca4bd2eaa695aae97008021607552d4a55554aba9a72dcb334dc39cf6785e0160588d2348de374792172e54334cd39ce771dc7160758d26e8de724791e00802a928d0080200802008024e53800802ab6990080200802a8e8c0080200802008024fd3eab2980080217c7d008025695900802749d2008023c4fb4bd2ea928daae9700802160754ad2a55554aaa9672dcb0d06f39cf65495116058729ca8de37390f30080217c5f008024711c0080274a5f008023c4f172e540d03439ce745d171607572a538de72390e40080200802190815414f008020080274dd335ce14bd2eaa695a8e8c008021607552d4a4a528aa29472dcb334dc0cc6e52147160588d234725c9328d900802008021906445515008020080274e6035cd772e54334cd0cc3344110160758d26e72652328ca00802008020080200802008020080200802a9e930080200802a8e8c0080200802008024fd3ea9a9200802a928d0080200802008024e53800802a96910080200802190814d935008020080274dd31847e0080217c7d008024d13300802749d2008021707a4bd2ea928da8e8c00802160754ad2a4a528a8a8b72dcb0d06f0cc6e4992516058729ca725c90b86b0080200802190642f8be008020080274e60184610080217c5f008022f4bd0080274a5f008021705c72e540d0340cc332c0b01607572a53726520b82e0080200802008028ee780080200802008028ea770080200802008028ee3b0080200802008029da3a0080200802008028ee3b0080200802008028ea3a00802008027adeb71dc70080200802a3a8e4791e0080200802a5e970080200802008024691aa6a9a008020080239ce771dc700802008028de374791e00802008020080200802008020080200802a66990080200802a5e970080200802008024691aa5a96008020080239ce745d1700802008028de37390e4008028320c0080271dc700802a3e8f008024791e00802a569500802008020080244d1300802a6a9a00802334cd0080271dc7008028d234008024791e00802008020080200802008020080200802a629800802a569500802008020080244d1300802a529400802334cd0080244110008028d23400802328ca92248a86a1a82a0008028be2f85a167d5f5a6a9aa42908320c7adeb71dc78be2fa3e8fa3a8e4791e82208a86a1a5e97008026adab85a164691aa6a9a912448320c39ce771dc76adaba3e8f8de374791e00802a729c0080200802008028521400802a669979de7a5695a82a0008025e17844d137d5f5a6a9a8fa3e334cd7adeb71dc75e1788d234a3a8e4791e0080200802a6e9b0080200802008027cdf3a629800802008020080241507008020080200802721e300802008020080241505008020080200802789c8008020080200802785e00080200802008024792100802008020080241505008020080200802721c800802008020080271dc70080200802008024791e008020080200802008020080200802008024912000802008020080248d2200802008020080247921008020080200802008020080200802008024812000802008020080247d1f0080200802008024791e0080200802008024150500802008020080240d030080200802008024150700802008020080240d060080200802008024150500802008020080241103008020080200802409020080200802008023fcff008020080200802405000080200802008023fcfe00802008027adef48d220080200802a3a8e4792100802008027adeb47d1f0080200802a3a9d4791e0080200802906818ee7800802008027d5f58ea770080200802a02418ee3b008020080280a019da3a008020080239cf648d2200802008028de3747921008020080239ce747d1f00802008028de724791e008020080276e6d8ee7800802008024691a8ea7700802008029a9db8ee3b0080200802555549da3a008020080239cf63d4f400802008028de37390f30080200802008028e6750080200802008028e2740080200802008028e6390080200802008029ce38008020080239ce7398e600802008028de72390e4008020080276e6d76a6c00802008024691a7666b00802008029a9db769da0080200802555549a5d900802008027adeb47d1f0080200802a3a8e4791e0080200802906418ee3b00802008027d5f58ea3a008020080239ce747d1f00802008028de374791e008020080276ddb8ee3b00802008024691a8ea3a0080200802008020080200802008027a9ec0080200802008027da044150700802008027d5f5721e3008020080280df641505008020080280a01789c800802008027adef785e0008020080200802479210080200802008020080200802008027a9ea0080200802008027d9f64150500802008027d5f5721c800802008027c9ee0080200802008027c5f04912000802008027adeb71dc70080200802008024791e00802008027b9ee0080200802008027b5ed48120008020080246d584150700802008024691a721e300802008025591b41505008020080255554789c80080200802008028e6390080200802008028e238008020080239ce7398e600802008028de37390e4008020080276ddb769da00802008024691a765d9008020080246d1b4150500802008024691a721c800802832100080248d2200802a3e8f0080247921008028320c0080247d1f00802a3e9e008024791e0080291e8a008028ee780080285a16008028ea7700802a2647008028ee3b0080288e22008029da3a00802334dc0080248d22008028d234008024792100802334cd0080247d1f008028d26e008024791e0080276268008028ee780080244d13008028ea7700802995d8008028ee3b0080252d4a008029da3a00802334dc0080236cda008028d23400802328d90080200802008028da710080200802008028d6700080200802008028da360080200802008029be3500802334cd00802330cc008028d26e00802328ca00802762680080275e670080244d130080275a6600802995d80080275dd70080252d4a00802991d6008028320c0080247d1f00802a3e8f008024791e0080291e47008028ee3b0080285a16008028ea3a00802334cd0080247d1f008028d234008024791e00802761d8008028ee3b0080244d13008028ea3a008020080200802008020080282e0d00802008020080285e2500802415070080285a1600802721e3008028921700802415050080288e2200802789c8008028321000802785e000802008020080247921008020080200802008020080282e0b00802008020080285e1700802415050080285a1600802721c80080284e0f00802008020080284a110080249120008028320c0080271dc70080200802008024791e0080283e0f00802008020080283a0e0080248120008024514e00802415070080244d1300802721e3008025311400802415050080252d4a00802789c80080200802008028da360080200802008028d63500802334cd00802330cc008028d23400802328ca00802761d80080275dd70080244d1300802759d6008024511400802415050080244d1300802721c8a4290832107adef48d228be2fa3e8fa3a8e47921a429f8320c7adeb47d1f8be31a3e9ea3a9d4791e9224891e8a906818ee788be2f85a167d5f58ea7792a49a2647a02418ee3b8be3188e2280a019da3a912448321039cf648d226adaba3e8f8de3747921912858320c39ce747d1f6adb4a3e9e8de724791e8fa3e334dc7adef48d225e1788d234a3a8e479218fa7c334cd7adeb47d1f5e1818d26ea3a9d4791e008026bdaf008024711c0080291a46008023c4f182208a729ca5e97008026adab81a064691aa5a969124467d9f39ce745d176adab90e438de37390e400802008025f17c4551500802008029024035cd779de7a5695a6e9b008025e17844d13795e5a52948fa3e334cd5b16c441105e1788d2348f63d328ca2f0bca5695a5e97008021605844d134691aa6a9a72dcb334cd39ce771dc7160588d2348de374791e00802a368d0080200802008024250900802a66990080200802a328c0080200802008024310ca62980080217c5f008024711c00802749d2008023c4f12f0bca368da5e9700802160582e4b94691aa5a9672dcb0d03439ce745d1716058729ca8de37390e400802008021906445515008020080274dd335cd72f0bca5695a328c008021605844d132e0b8a529472dcb334cd0cc3344110160588d234725c9328ca00802008020080200802008020080200802a4e930080200802a328c0080200802008024310ca4a9200802a368d0080200802008024250900802a4691a42908320c7adeb47d1f8be2fa3e8fa3a8e4791e9224891e47906418ee3b8be2f85a167d5f58ea3a912448320c39ce747d1f6adaba3e8f8de374791e8fa3e334cd7adeb47d1f5e1788d234a3a8e4791e0080200802190642f8be008020080274dd3184610080217c5f008022f4bd00802749d2008021705c2f0bca368da328c00802160582e4b92e0b8a2e8b72dcb0d0340cc332c0b016058729ca725c90b82e00802008027adef48d2200802008027a9ea4792100802008026298a4150500802008026318c40d0300802008027adeb47d1f00802008027a9ec4791e00802008027adeb47d1f00802008027a9ea4791e00802008026298d4150700802008026318c40d06008020080262d8a4150500802008026258841103008020080261d87409020080200802008023fcff008020080261d86405000080200802008023fcfe008020080239cf6785e0008020080200802479210080200802008023aced008020080200802719df0080200802008023aceb008020080200802779c6008020080200802008020080200802394e800802008020080200802569590080200802008023c4fb008020080246d58290a900802008024691a4655700802008025591b290a400802008025555454d19008020080239cf654951008020080200802390f300802008023e8f00080200802008023e4f849120008020080239ce771dc70080200802008024791e00802008023c0f00080200802008023bcef481200080200802008023aceb008020080200802719c6008020080200802008020080200802394e5008020080200802008024711c0080200802008023c4f1008020080246d1b290a400802008024691a46519008020080239cf648d220080200802394e5479210080200802294a54150500802008022a0a840d03008020080239ce747d1f0080200802394e84791e008020080239ce747d1f0080200802394e54791e0080200802294aa4150700802008022a0a840d060080200802298a541505008020080228ca24110300802008020080200802008020080200802475180080200802008023f4fc0080200802008023c4fb00802008023e8f00080200802008023e4f83dcee0080200802008020080200802008020080246118008020080239ce745d17008020080200802390e40080200802008023c8f20080200802008023c4f100802008023c0f00080200802008023bcef3b8ee00802008022789e409020080200802008023fcff00802008022789d405000080200802008023fcfe0080200802008023aceb0080200802008023a4e9008020080239cf63d4f40080200802394e5390f30080200802294a5290a400802008022a0a8280a00080200802008023aced0080200802008023a4ec0080200802008023aceb0080200802008023a8e9008020080239ce7398e60080200802394e8390e4008020080239ce7398e60080200802394e5390e40080200802008022bcaf0080200802008022b0ac0080200802008022b8ad0080200802008022b0ab0080200802294aa290a900802008022a0a8280a70080200802298a5290a4008020080228ca2284a000802008022789e27c9f0080200802008022689a00802008022789d2709b0080200802008022689900802832100080248d220080282e0b0080247921008026f5bd0080241505008026fdbf0080240d03008028320c0080247d1f0080282e0d008024791e008028320c0080247d1f0080282e0b008024791e008026f5c00080241507008026fdbf0080240d06008026f9bd0080241505008026f1bb0080241103008026e9ba00802409020080200802008023fcff008026e9b900802405000080200802008023fcfe00802334dc00802785e000802008020080247921008020080200802344d3008020080200802715dd008020080200802344d1008020080200802771c5008020080200802008020080232cce00802008020080200802008025414f00802008020080235ce1008024514e00802234920080244d13008024494d0080253114008022348d0080252d4a008025251200802334dc0080252147008020080200802328d900802380d600802008020080237cde008024912000802334cd0080271dc70080200802008024791e00802358d6008020080200802354d50080248120008020080200802344d1008020080200802715c5008020080200802008020080232ccb00802008020080200802008024551500802008020080235cd70080245114008022348d0080244d13008024491200802334dc0080248d220080232ccb0080247921008022388e008024150500802244910080240d0300802334cd0080247d1f0080232cce008024791e00802334cd0080247d1f0080232ccb008024791e0080223893008024150700802244910080240d060080223c8e0080241505008022308b0080241103008020080200802008020080200802008024591100802008020080238ce200802008020080235ce100802380d600802008020080237cde00802374d4008020080200802008020080200802008024451100802334cd0080244110008020080200802328ca008020080200802360d800802008020080235cd700802358d6008020080200802354d500802350d40080221c8700802409020080200802008023fcff0080221c8600802405000080200802008023fcfe008020080200802344d100802008020080233ccf00802334dc0080236cda0080232ccb00802328d9008022388e008022348d00802244910080222489008020080200802344d300802008020080233cd2008020080200802344d1008020080200802340cf00802334cd00802330cc0080232cce00802328ca00802334cd00802330cc0080232ccb00802328ca008020080200802260980080200802008022549500802008020080225c960080200802008022549400802238930080223492008022449100802224900080223c8e008022348d008022308b00802228890080221c87008022208800802008020080220c830080221c86008022148400802008020080220c828220891e8a76e6d8ee786adab85a164691a8ea778721ba26479a9db8ee3b6adb488e22555549da3a008026bdb8008023f4fc0080291a46008023c4fb9124467db139cf63d4f46adab90e438de37390f3008026bdaf008023c8f20080291a88008023c4f10080291687008028e6750080285214008028e27400802a1a45008028e6390080287e1e008029ce389128567d9f39ce7398e66adb490e848de72390e48220890a8376e6d76a6c6adab81a064691a7666b8721ba0a429a9db769da6adb486618555549a5d979de776268906818ee785e17844d137d5f58ea777edfa995d8a02418ee3b5e18152d4a80a019da3a00802008025f18538ce200802008029024035ce18fa3e334dc5b17e36cda5e1788d2348f63d328d900802008025f17c360d800802008029027f35cd700802008028fe7e8da7100802008027cdf38d67000802008029f63f8da3600802008027f9fd9be358fa7c334cd5b16c330cc5e1818d26e8f67b328ca79de7762688f27a75e675e17844d13795e575a667edfa995d89e63c75dd75e18152d4a7e1f7991d672dcb334dc39cf648d22160588d2348de374792172e54334cd39ce747d1f160758d26e8de724791e2f0bc7626876e6d8ee781605844d134691a8ea774bd2e995d89a9db8ee3b1607552d4a555549da3a0080217c7d008023f4fc00802749d2008023c4fb72dcb0d06f39cf63d4f416058729ca8de37390f30080217c5f008023c8f20080274a5f008023c4f10080273a59008028e6750080242509008028e27400802959ce008028e639008024e538008029ce3872e540d03439ce7398e61607572a538de72390e400802008021908138ce2008020080274dd335ce172dcb334dc0cc6e36cda160588d234725c9328d9008020080219064360d8008020080274e6035cd700802008027465e8da7100802008024310c8d670008020080296dd18da3600802008024fd3e9be3572e54334cd0cc33330cc160758d26e72652328ca2f0bc7125176e6d76a6c160582e4b94691a7666b4bd2e935c49a9db769da160754ad2a555549a5d92f0bc7626870e5075e671605844d132e0b875a664bd2e995d8931c375dd71607552d4a4a528991d60080200802190812007f008020080274dd31847e0080217c7d008021f07b00802749d2008021707a72dcb0d06f0cc6e1b46c16058729ca725c90b86b0080200802008027566300802008020080275262008020080200802755d5008020080200802985d400802008021906418c63008020080274e60184610080217c5f008021785e0080274a5f008021705c00802008027465e7425d00802008024310c73e5c008020080296dd1741d000802008024fd3e969cf0080273a5900802736580080242509008027325700802959ce00802735cd008024e53800802955cc72e540d0340cc330c8321607572a53726520b82e2f0bc7125170e5070a4f160582e4b92e0b87064e4bd2e935c4931c3709c2160754ad2a4a52892dc18b22e0080200802008028ae2d82e0d7a9ec008029224885e257da04415078be2f85a167d5f5721e392a498921780df6415058be3188e2280a01789c800802832107adef785e0008020080200802479218b22c0080200802008028ae2b82e0b7a9ea008029224885e177d9f6415058be2f85a167d5f5721c8008028320c7adeb71dc70080200802008024791e681a3008020080200802679a282e0d394e8008028220891e4776ddb8ee3b6adab85a164691a8ea3a008026bdaf008023c8f20080291a46008023c4f10080291645008028e6390080285214008028e2389124467d9f39ce7398e66adab90e438de37390e4681a00080200802008026799e82e0b394e5008028220890a4276ddb769da6adab81a064691a765d95b5700080200802008025ad6f32cce7a9ec0080279de7761d8906418ee3b5e17844d137d5f58ea3a00802008025f17c360d800802008029024035cd700802008028fe3f8da3600802008027cdf38d6358fa3e334cd5b16c330cc5e1788d2348f63d328ca5b56d0080200802008025ad6b32ccb7a9ea0080279de7761d88f23c75dd75e17844d13795e5759d672dcb334cd39ce747d1f160588d2348de374791e2f0bc761d876ddb8ee3b1605844d134691a8ea3a0080217c5f008023c8f200802749d2008023c4f100802739ce008028e6390080242509008028e23872dcb0d03439ce7398e616058729ca8de37390e4008020080219064360d8008020080274dd335cd70080200802745d18da3600802008024310c8d63572dcb334cd0cc33330cc160588d234725c9328ca8ce3284e0f7c9ee008028be3184a117c5f0491208b22c832107adef48d228ae2b82e0b7a9ea479218c23083e0f7b9ee008028be2f83a0e7b5ed481208b22e8320c7adeb47d1f8ae2d82e0d7a9ec4791e8b22c8320c7adeb47d1f8ae2b82e0b7a9ea4791e8aa2a6f5bd6298a4150589e276fdbf6318c40d038aa2a6f5c06298d4150789e276fdbf6318c40d068a6286f9bd62d8a4150589e266f1bb6258841103008026e9ba61d87409020080200802008023fcff008026e9b961d86405000080200802008023fcfe8220885e2546d58415076adab85a164691a721e38721b892175591b415056adb488e2255554789c8008028321039cf6785e00080200802008024792100802008020080200802008026b9b000802008020080285621008023aced008028521400802719df0080288215008023aceb0080287e1e00802779c6681a3008020080200802679a2675a1394e800802008026bdb800802569590080200802008023c4fb8220881e1d46d58290a96adab81a064691a465578721b86a075591b290a46adb4866185555454d190080267db139cf654951008020080200802390f38220885e1746d1b415056adab85a164691a721c8008028320c39ce771dc70080200802008024791e00802008020080200802008026b9ae00802008020080285615008023aceb008028521400802719c6681a00080200802008026799e6759d394e5008026ddb684e0f3e8f0008026adb484a113e4f849120681a08321039cf648d226799e82e0b394e5479216b5ad83e0f3c0f0008026adab83a0e3bcef48120681a38320c39ce747d1f679a282e0d394e84791e681a08320c39ce747d1f6799e82e0b394e54791e008026d5ac00802008020080282a090080247518008026bdaf008024711c0080200802008023c4f18220881e0746d1b290a46adab81a064691a46519008026b1ac0080200802008028160500802461180080267d9f39ce745d17008020080200802390e479de74514e7da04415075e17844d137d5f5721e37edfa5311480df6415055e18152d4a80a01789c800802334dc7adef785e0008020080200802479210080200802008020080200802008025ed7d0080200802008027d200344d300802008027cdf3715dd00802008027fdf4344d100802008027f9fd771c55b5700080200802008025ad6f32cce5a96e0080200802008025f1855414f00802008020080235ce179de74514e799fc234925e17844d13795e54494d7edfa531147e5e62348d5e18152d4a7e1f75251200802334dc5b17e52147008020080200802328d979de7451147d9f6415055e17844d137d5f5721c800802334cd7adeb71dc70080200802008024791e0080200802008020080200802008025ed7b0080200802008027d1f4344d100802008027cdf3715c55b56d0080200802008025ad6b32ccb5a96a0080261183380d67c9ee008025e18137cde7c5f0491205b56d334dc7adef48d225ad6b32ccb7a9ea479215e97a358d67b9ee008025e178354d57b5ed481205b570334cd7adeb47d1f5ad6f32cce7a9ec4791e5b56d334cd7adeb47d1f5ad6b32ccb7a9ea4791e0080200802609790080200802008027a5e84591100802008025f17c4551500802008020080235cd779de745114799e62348d5e17844d13795e54491200802008025e579008020080200802791e44451100802334cd5b16c44110008020080200802328ca0d4390080200802008020c43832cce394e8008022f0bc4514e46d58415071605844d134691a721e34bd2e531145591b415051607552d4a55554789c800802334dc39cf6785e000802008020080247921008024293c008023aced008024250900802719df008024e90a008023aceb008024e53800802779c60d4390080200802008020c4380c037394e800802008020080243542344d300802008024310c715dd00802008025010d344d100802008024fd3e771c50d4390080200802008020c43832cce0bc36008020d4350080200802008020c43132ccb394e5008022f0bc711c476ddb769da160582e4b94691a765d92f0bc761d870dc375dd71605844d132e0b8759d6008020080200802755d5008020080200802751d400802008021906418c63008020080274dd3184610080217c5f008021785e00802749d2008021705c0080200802745d1741d000802008024310c73dcf00802739ce00802735cd008024250900802731cc72dcb0d0340cc330c83216058729ca725c90b82e2f0bc4511446d1b415051605844d134691a721c800802334cd39ce771dc70080200802008024791e008024290a008023aceb008024250900802719c60d4350080200802008020c4310c030394e50080200802008024350d344d100802008024310c715c50d4350080200802008020c43132ccb0bc2f008022f0bc711c470dc3709c2160582e4b92e0b8705c16699a6f5bd294a54150564d936fdbf2a0a840d036699a6f5c0294aa4150764d936fdbf2a0a840d0665d966f9bd298a54150564d926f1bb28ca241103008026e9ba2789e409020080200802008023fcff008026e9b92789d405000080200802008023fcfe008026bdb8008023f4fc008026b9ae008023c4fb6ddb66d5ac3e8f0008026adb46cdb23e4f83dcee00802699a6008023aceb008026a1a8008023a4e9681a067db139cf63d4f46799e6759d394e5390f3008026bdaf008023c8f2008026b9b0008023c4f1008026bdaf008023c8f2008026b9ae008023c4f16b5ad6b1ac3c0f0008026adab6a9aa3bcef3b8ee00802699a9008023aced008026a1a8008023a4ec0080269da6008023aceb00802695a4008023a8e9681a367d9f39ce7398e6679a2675a1394e8390e4681a067d9f39ce7398e66799e6759d394e5390e46699a65194294a5290a464d93661982a0a8280a0008026719c008022bcaf0080200802008022b0ac008026719b008022b8ad0080200802008022b0ab6699a65199294aa290a964d93661982a0a8280a765d9665594298a5290a464d926459028ca2284a00080263d8f2789e27c9f0080200802008022689a0080263d8e2789d2709b0080200802008022689959d672388e6298a4150558160244916318c40d0359d67238936298d4150758160244916318c40d065916323c8e62d8a415055815f2308b62588411030080221c8761d87409020080200802008023fcff0080221c8661d86405000080200802008023fcfe00802008025f18538ce200802008025ed7b35ce161183380d660979008025e18137cde6017f374d400802008025cd73344d100802008025d57533ccf5b56d334dc5b17e36cda5ad6b32ccb5a96a328d900802008025f17c360d800802008025ed7d35cd700802008025f17c360d800802008025ed7b35cd75e97a358d65e579008025e178354d55dd77350d400802008025cd76344d300802008025d57533cd200802008025d173344d100802008025c971340cf5b570334cd5b16c330cc5ad6f32cce5a96e328ca5b56d334cd5b16c330cc5ad6b32ccb5a96a328ca59d672388e585612348d5816024491595652248900802008025a569260980080200802008022549500802008025a56825c960080200802008022549459d67238935856623492581602449159565224905916323c8e589612348d5815f2308b5795d228890080221c875715c2208800802008020080220c830080221c865715b2148400802008020080220c820080217c7d00802569590080200802008023c4fb2f0bc2ed3246d58290a9160582e4b94691a465574bd2e4b4bb5591b290a4160754ad2a5555454d19008020d06f39cf654951008020080200802390f30080200802190815414f00802008020080235ce12f0bc4514e2e931234921605844d132e0b84494d4bd2e531144b0ba2348d1607552d4a4a5285251200802334dc0cc6e52147008020080200802328d90080200802008021a06a00802008020080243d460080200802008021a0680080200802008025150f00802008020080200802008020080218865008020080200802008020080200802174600080200802008020080200802511430080200802008022d4c60080200802435421244e00802008024310c42d4100802008025010d1244900802008024fd3e4f50b008024293c008020f8430080242509008024213b008024e90a008020f83e008024e538008024dd080d4390080200802008020c4380c0370bc36008020080200802190814d9350080200802008021847e0080217c7d008024d1330080200802008021707a2f0bc2ed322e9310481c160582e4b92e0b82dd304bd2e4b4bb4b0ba04812160754ad2a4a52849cb7008020d06f0cc6e499250080200802008020b86b1e478380d63e8f0008021607537cde3e4f8491200d435334dc39cf648d220c43132ccb394e54792116c5b358d63c0f00080216058354d53bcef481200d439334cd39ce747d1f0c43832cce394e84791e0d435334cd39ce747d1f0c43132ccb394e54791e008021dc5a008020080200802308c100802475180080217c5f008024711c0080200802008023c4f12f0bc2ecbb46d1b290a4160582e4b94691a46519008021685a0080200802008022c8b20080246118008020d03439ce745d17008020080200802390e400802008021d859008020080200802314c4459110080200802190644551500802008020080235cd72f0bc451142e8ba2348d1605844d132e0b8449120080200802164590080200802008022d0b44451100802334cd0cc3344110008020080200802328ca0080200802008021a06800802008020080243d0f008020080200802008020080200802188620080200802008020080200802008021745d00802008020080200802008024390e0080200802008022d4b500802008024350d1244900802008024310c42d0b008024290a008020f83e008024250900802421080d4350080200802008020c4310c0300bc2f0080207c1f2388e294a54150504411244912a0a840d0307c1f23893294aa4150704411244912a0a840d060601723c8e298a541505044102308b28ca2411030080221c872789e409020080200802008023fcff0080221c862789d405000080200802008023fcfe0080217c7d008023f4fc008021745d008023c4fb1e4781dc5a3e8f000802160751d0733e4f83dcee008020fc3f008023aceb0080210842008023a4e90d4350d06f39cf63d4f40c4310c030394e5390f30080217c5f008023c8f20080217460008023c4f10080217c5f008023c8f2008021745d008023c4f116c5b1685a3c0f0008021605815c573bcef3b8ee008020fc44008023aced0080210842008023a4ec008021003f008023aceb008020f43c008023a8e90d4390d03439ce7398e60c4380c037394e8390e40d4350d03439ce7398e60c4310c030394e5390e400802008021908138ce200802008021886235ce11e478380d61d859008021607537cde1c871374d400802008021284a344d100802008021344d33ccf0d435334dc0cc6e36cda0c43132ccb0bc2f328d9008020080219064360d800802008021886535cd7008020080219064360d800802008021886235cd716c5b358d6164590080216058354d515856350d400802008021284f344d300802008021344d33cd2008020080212c4a344d1008020080212047340cf0d439334cd0cc33330cc0c43832cce0bc36328ca0d435334cd0cc33330cc0c43132ccb0bc2f328ca00802008020080200802008020080200802324bf008020080200802320c70080200802008022d4c600802008021d859008020080200802314c430cb3008021dc5a008020080200802308c100802300b1008020080200802008020080200802008022fcbf0080200802190642f8be008020080200802184610080217c5f008022f4bd0080200802008021705c2f0bc2ecbb2e8ba04812160582e4b92e0b82dcb70080200802008022d8b60080200802008022d4b50080200802164590080200802008022d0b42ccb3008021685a0080200802008022c8b2008022c4b1008020d0340cc332c0b00080200802008020b82e07c1f05415294a5290a40441106c1b2a0a8280a00080209425008022bcaf0080200802008022b0ac0080209424008022b8ad0080200802008022b0ab07c1f0541e294aa290a90441106c1b2a0a8280a70601705815298a5290a40441003c0e28ca2284a000802020082789e27c9f0080200802008022689a00802020072789d2709b0080200802008022689907c1f2388e04c132348d04411244910681a2248900802008020b02c260980080200802008022549500802008020b02b25c960080200802008022549407c1f2389304c1d2349204411244910681a224900601723c8e050132348d044102308b0340c228890080221c87018062208800802008020080220c830080221c86018052148400802008020080220c820080200802008021a068008020080200802198660080200802190812007f0080200802188621847e0080217c7d008021f07b008021745d008021707a1e4781dc5a1d85900802160751d0731c8711c05500802008021284a1244900802008021344d11445008020fc3f008020f83e0080210842008020e83a0d4350d06f0cc6e1b46c0c4310c0300bc2f0b86b0080200802008021a06a008020080200802198690080200802008021a06800802008020080219c6600802008021906418c630080200802188651846100802008021906418c63008020080218862184610080217c5f008021785e0080217460008021705c0080217c5f008021785e008021745d008021705c16c5b1685a16459008021605815c571585615455008020080200802150540080200802008021445100802008020080214c520080200802008021445000802008021284f1244e00802008021344d1144c008020080212c4a1244900802008021204711845008020fc44008020f8430080210842008020e841008021003f008020f83e008020f43c008020ec3a0d4390d0340cc330c8320c4380c0370bc360b82e0d4350d0340cc330c8320c4310c0300bc2f0b82e07c1f0541504c13048120441106c1b0681a0280a00802008020b02c0b42d0080200802008020a02800802008020b02b0a8290080200802008020a027008020942500802098260080200802008020842100802094240080208c220080200802008020842007c1f0541e04c1d0481c0441106c1b0681a02819060170581505013048120441003c0e0340c02c0a008020080200802008020080200802008020080200802020080180602409008020080200802004010080202007018050100300802008020080200400⟩)
    (lowerCover 3 277 ⟨9, 0x11289c3a210c8442e0f06854260b03824461b0f80c0a00ff73395c8e371385f0f77b3d5e8f36a34d9ece66b49a2d07f3f5f8fb7d3e5c0df6d365bcdd6e36daed66ab61e4f1763ade0ef773b5d2e873ba98cc56232992c86130578c05dae972bf5f2f570b65bb3196c363ad16ab359271369a4ca612a934a2492e9648a3d208e46a31148b44a2162b057ab95aaa542a54eac55a9948a551a89429f502793a8743214de6d361acdc6a401f8fa7c3f9ecbc5d2c960ae5c2d969088341204d26832990c66733188c0612f9e8f2763a9d0f077399c4e4702b140a64d25130924b24154a84f27148a2471e8f076391d0e06e361a9188a442110c82401f8f86833140984e25180b85e2d100703c1f0d8743432188904423108b0542b148642a17098602816090381a0c088401e0b038240a0a030200802018062800⟩ ⟨9, 0x33d9dce66f3599cc65f2d95ca64f2591c863f1d8dc662f1588c36170782c0dfefb7cbd5e6f176badcee570b7dbad96bb4da2cf66b258ec35faed6eb558abd5aa952a853a994aa451a8b43a15067f3d9dce66f369a4ca632f974b2572a9449e4b23914823f1e8ec6e33178ac4e23108743215098441e0b0481c05fefd7e3edf4f97c3d9e8f378bc1dcec75ba9d2e773395c6e16fb79badc6db69b0d66ab4da4d167b3998ca643198ac360afd7abb5d2e16cb4592c15cac552a14ea551a89409f4f271369a4c25d2a9449a45208f46a311689442190a8441a04fe7d3d9e4ee75399c4e06e369acd46833194c66230178ba5b2d160ae552a148a04f269309649241188a4421904803f1e8f0763a1c0d86a33190c05e2d158a450261208c44210f8783a1c0d86830170b050261107834180b0481c0a04018040200⟩ ⟨8, 0xdee4dae0d8d5d6c0bec5c3bcb7b9d4caceb1b3afe5d4dec9c8da949391da90e4cdcce0adacaae0a97bd87a73d5727179d67877d4d1d3d0d2d1d0cfde8fddcada89dcc88eca8dc9c7db93da84d991c886e4a8e3cee0a2e2cca7cea6cdcbe1ace09ddfaacc9fc0706fbe6ec57675c3746dbc6c6a6bb35857b756b15b5ab959555253d868d77bd55ed662b150b3514faf4e8f8e8d8c8b948a938281929180898186857f90888783827f84817e807d7ca8a7a6a5a4ada3ac9b9aabaa99a29a9f9e98a9a1a09c9b989d9a97999695677b667ac173c03fbf71be3d5cbd6fc679c54dc477c34b60c275bc30bb6db32ab86ab728b12eba6bb92c696867666564733c72397138375f5e5c706f355d6e794a7847774645636260767543617424b557b65ab455b119b31ab052b253af176d236c6a1d1c6b201fae4f3c3b3a3f393e38363d37343533324a49484d474c46444b45424341403130245857122b565b5a162f59550e0b0d54520a530c092322212a0d291d1b281c2e0b2d201e2c1f0850514f042725264e1112100f151614130e08190b1a0d18070a050c0617090203040100⟩ ⟨9, 0x804020100806080100804020100c14020100804020100805de0100804020100bb002018300402017541608017e004020155c15de017b00402014b3b2080100804020100bf802017e004020155bedde0100804020100805f0017b00402014b3b1ea015e8040201143b1de015e8040201142f1de015e8040201143b1760100804020100804031000806260100805b11000c50020100b900310008040201008058a0100804020100b1002015e8040201142f176010080402f30080402f200805a6b9008060886008061a0100805071000804ccb900805de8600804020100804030f008061a0100805070c00804cc8000805de6300b7c02b900c14028600c2c0201009f403100096c02b900bb0028600804020100804030e00c2c0201009f4030a0096c027a00bb0025880452260175391b1108337da6b97541608866ec521a0155b9107107e37cccb955c15de8600c48020100b88030f68c2e26014b1f5b1107b16da6b94b3b2088600806220100805ad0e0080402710080402ba0080402b900804028600804020100804028800804028700804028600804027100804027000804026f00804026e00805a68700806088600805f2f300805b0f200804cc8700805de86008059af30080506f200804020100805a40100805b27100805b0ba00805a6b900804028600805aa0100805a8880080402f10080402f000804cc6500805de63008059acc0080506cb0080508710080506ba00b7c028700c14028600bfc02f300b9002f20096c028700bb0028600b2802f3009f402f200804020100b78020100b94027100b9002ba00b7c02b900804028600b84020100b8002880080402ee0080402ed0096c025a00bb0025800b2802c9009f402c8009f80271009f402ba00abc028500bf8026c6ec4a1a0155b6d070c7e298cc8055bedde6300805347f00805f06168c2e22014b1f59f0a7b16d227a4b3b1ea582a42e1a01141f507105e96cccb9143b1de8600c0c0201009cc030f00806040100804ed0e008bc028500b10026c2a40e1a0114145070c5e864cc80142f1de6300804667f008058a612a42e0401141f4a10a5e96c307a143b1765800804020100804030900806040100804ed0800c0c0201009cc03078337da687754160886803fdf2f375391b0f27e37ccc8755c15de867b16da6874b3b20886008046656008058a30008bc025500b10022c2a40e040114144a1015e8643048142f1761300805a68700805a486008053a7100805387000805366f00804026e00804ccb900804028600804d60100804d4880080402680080402b800804020100804c80100804028500804026c00805084400805068200804cc8700804c886008048a7100804867000804020100804028100804cc8000804026300804026d00804026c00804d60100804d46900804826f00804026e00804026800804026700804cc6500804c863008040247008040246008048a4400804864200804824000804023f00b7c028700b78028600ac8027100ac4027000ac0026f00804026e0096c02b90080402860098002010097c028800804025d0080402b700804020100964020100804027f008040261009f8023b009f4027c0096c0287009640286008f00271008e8027000804020100804027b0096c027a0080402580080402620080402610098002010097c025e008e0026f00804026e00804025d00804025c0096c025a00964025800804023e00804023d008f0023b008e80239008e0023700804023674804020174379a40180395b27175391b0ba00b7da6b90080402866ebfd9af355b9106f200abc026d00bf8026c00bf402f100b8802f07e298cc6555bedde6353804020152b78c8016ebe99acc55b6d06cb68b29f2f34b1f5b0f200805346200805f06100805eeee00805aced7b16d225a4b3b1ea5849004020148165a40168b29e8c94b1f59ec85e96ccc87143b1de862a3299af3141f506f2008bc026d00b10026c00b0002f1009cc02f05e864cc65142f1de63008046662008058a610080586ee00804eced5e96c305a143b1765875b85aa0175381a88874b7da68774379a48673ac93a71732c5387000ac1366f00804026e6eb95087155b9106ba00b7cccb900804028600804020100ab8020100b8c026800b8802b853804020152a90c80156b84d60155b80d48853b7ccc8752b78c88600abc028500804026c6eb71084455b6d068200ab0020100b68028100a98cc80008040263689f9b2714b1f5b0ba0096da6b900804028600804020100805320100805ae5d00805acb7490040201481651e014c181aa014b17da8884916da68748165a48600805347f008040261689f9a03b4b1f59e7c008052e01008059c7b0096d227a0080402580d00402010b164c8012a2d99acc1414506cb2a3296ac9141f4a0c80080402c70080402c6008046632008058a30008bc022e00b10022c0080586c200804ecc100b0002bf009cc02be5e8643017142f176132a1f90871141f506ba0096cccb9008040286009d00268009cc02b80d00402010b054c80100804ee5d00804ecb70d00402010b16428012a2d96ab414144a0b3512c88a71502c4867000ac0826f00804026e00abc026d00ab8026c56ab0d60155aa8d46900aa4026800aa0026753a98cc6552a90c86300a8c0247008040246512848a445027c864200a78824000804023f468f13a71458e93870008e1366f00804026e0080534620080532614c1812e014b17d2a5e00805285d00805265c4916d225a481651e58008051c3e00804023d468f1183b458e91439008e1123700804023615980d6011417cd4880d16ccc870b164c886008bc028500804026c2a14d0844141450682008a8020100928028100864cc8000804026300804667f0080402612a1f8a43b141f4a07c00804520100804987b0096c307a008040258008040235008040279008040201008046201008040201008b4020100804027800804024d00804ee2100804ec75009d0021d009cc02720d00402010b0542801060f08a71040e88670008e0826f00804026e008bc026d008b4026c158a8d6011409cd4690087802680087002670d064cc650b054c8630080466620080462611598052011417c4c5e00804445d00804405c0d16c305a0b1642858008040201008040257008046656008040230008bc025500804022c2a14ca40914144a04f00804024e00804024d00804520100804984b008a802010092802490086430480080402130083c02470080402460602c8a440401c864200810824000804023f00804243e00804023d060f0143b040e80c39008e00637008040236008040235008040234008046632008046230008bc022e008b4022c158a852011409c4c2500804022400804022300804442100804401f00878021d00870021b0d06430170b05428130080424110080402100083c020e00804020d0602c14090401c0c05008040201008040201008100602008040200⟩)
    [[]] (by
      unfold Machine.forward Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel) (by
      unfold Machine.backward Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (x, n): (Ey (Ez ((((n=x+y+z) & (GE[x]=@1)) & (GE[y]=@1)) & (GE[z]=@1))))
def m8 := table 2 0x76aeb9aaaa2289 ⟨6, 0xdf7df7de9de7de6de9de9de9de8de9c69c27de9df2deade9de9de5de8de7de6de5dd8dd7dd6dd5d26d29d29d29d28d29da9d72d2ad29be9ce54293e7726729ddfddddd4ddf4193cd7297297287298a9872ddfddf70a719ddeddf719719c68c27be6ba5b58b17ad6dd572a7293296a54283e73262e5ddfde4de3ddf70e719899860ddfdd3ddeddd71b719319689198157096dd5dd4dd3dd2dd140e3cd30a2c9dc8dc7184143081dc0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m8_spec : m8.Recognizes (fun v => (∃ x_y : Nat, (∃ x_z : Nat, ((((v 1 = v 0 + x_y + x_z) ∧ (wordGE.get (v 0) = 1)) ∧ (wordGE.get (x_y) = 1)) ∧ (wordGE.get (x_z) = 1))))) :=
  m7_spec.project m8
    (pairCover 3 612 ⟨9, 0x36964983b12025b06e34958aa52288b926d84ba58dc6978198ac5554070a451793b07a33172a0642c158a420e889c42210e48a411d128444e0b1080c10c2f05424520db6f375510e88430da398442c4e591106430140b41e0d0a84c1498058140e091186b8db90d6c43e030280231169a30a1c76841d0dd0cf013890f0230c860e4163f9e950763a9d102b10702c12420502006715411558401f27db4fc7db6dfee66e395269272365c68f71385f0d47bbd9a4f5683d186ed79b24cacd429b83cc66a34d0a693298d9ece30334bebc3c87976d268ae0e6d05b9c0ac550f138a4517f3f52e967e3edb68d7d271f29b7037db8986d451b2918a2411c956f375b8906da6628d76b251aa936c451e484789795aec3c3acb85a53294e4a3783bcccee76ba5d04273aa1d46f633158879652d592c8399c184c1132f04a2e600703c1b0d17576ba5cafd7c5b5eae02a135b2dc246d6632d0a676198628596394d68b559ac9189c45a6d35144cc51309549a5125144bc512c9147a411d1446c51188a45a2628881e8f162845820d5e8219ab95aaa542a54e3218ab0f0ab3b8b05629532914a7251a888c110803d42444f90940434f1053a3f329910e8642c50de68368e4d86b8a1b8c46a401e4fc4c3e9f03c4f3f9ccf6701a1784f1417c50ba542c888b0572e0aa285b2d06628180a05a283b420e9063741204d31434196286431c50cf1433188c0612f9e8f2203b078ea1d3a090f0233b9cce218391c2285614140611429c505a4d251300a1f2492c90558a1503d14279383914291442e478a4507b141e0ec723a1c4506e368a0d41c462282c880921028860820900063f1f4506914198a04c2712c50602e8a0be282d100703d140f86c3a1a8a0ca28311208846218a0b2282a8a0ae28290c8542e130c0502c128a0381b1406450231408452280f0581c12050501810048a450040300c522800⟩ ⟨6, 0x9942a97d9d29a5f7dc659db5d34caaaa99238e2860aa3a5f6db7dc71965ba5f676d34d34caa9238a0a697f1c30c706746e9a69a5f7df7dc71c669a5c65f6597df674d31c70c29719674d349e79a6a699a675451f40f3cd7545103cda697dc28a71964a29f7dc659d34d34d34d34d34d34d34d34a697df7dc719a69659a679e77e69a9a669a9a69a69a5d7595147d040f34d75451f3cdd34db5db5d74d34d34d34db4db5d76db5d74d34bf3cf4d34d34d2fcf3a69a5f7df7df71971c719a29ca9c9c65965e7e9a69a5f70a2997197df7df7ca71c29c65f7df7dc65c65c719719668a69ca9cb2c9e7d9719659c71c30bf1c70c31c70c2fbeebafbeebadb6cb6db2caebaa9aaaa69a6991f91c39c6637e38df7e286089986181f7dc6d971c6db71c659659aa9a6996aaa9aaaa69a65a697e470e7198df7e26607e49247238df8e37df8998618228a1860828a279e69a5a279e8a279e69a59669a595f4dc71b71965e79d74c65a6897d37df71b6dc65c71b6dc71965e75d79e75d3196896596986175d86175d65965555144d040e38f3cd34c28a2545134d45134d040e3cf34d41038e3cf34d49245149245130c28a2cb24930c28a2cb2492082071c61841050c31861041450c3042081077000⟩ ⟨10, 0x5f57e36a505f5d234cd81f88136a501f94b34cd81f881202431f94b1b07d5f57e34e5b5f58c34cd81f88134e5b1f8bf34cd81f8811b2561f8bf1b07d008028857400802355378dd7d34cd38d9d68b4d35f18f885745e98e355378687e34cd3865698b4d31f0cd885741e0cb35537008028716f008022e52f8687e1b06c8656985c6c1f0cd845601e0cb1d8ca0080234cd3008027fca40080298dfc008023553700802344dc008028b5b50080298174008027ed068a92434cd38a6287fca45f18f98dfc5e98e355375f57d2789e5f5d634cd38ddd3344dc8d9d68b5b57cc4234cd37c9f17fca41f0cd98dfc1e0cb355371f87e2789e1f96934cd30080221485008027dc7300802989f5008022e52f7cc421b06c7c9f17c03d5f5d3279f95f60b34db51f953279f91f9c334db58099298174805907ed0686953344dc865698b5b51f0cd985e41e0cb1d8ca1f87e0a4291f9691b06c798e89817478ce47ed060080220c9600802875580080297d6f008027d0f7869531a4898656985d52798e89796078ce4788e21f9530a5e01f9c31b1525f57d34cd35f60b34cd31f87e34cd31f9c334cd31f87e1b06c1f9c31b06c0080234cd3008026f0a40080234cd30080234e5c0080234e5b0080234cd8008026f4d300802379b20080234cd300802818d38292434cd347a086f0a45f57d2789e5f60b34cd36984234cd30dda46f0a41f87e2789e1f9c334cd30080221485008026b073698421b06c0dda468c3d5f5d134cd35f65d34e5c5f57d34cd35f5d634cd31f87e34cd31f96934cd30080234cd3008024c6510080236a500080234cd80080293cda00802598dd0080234cd30080258d310080291d08008025cd371f87e1b06c1f9691b06c0080234cd3008026b8d31f87e0a4291f9c31b06c8317d34cd366a0b818d35f57e34e5b5f5d234cd8611d16f4d35e9d0379b27357d34cd35ea0b6b8d37107e34cd33f9c3818d31f94a34cd31fa5834e5c1f88134e5b1f94b34cd82514a6f4d31e148379b20080221485008022165a008022165900802214bc008026e485008023219e1f94a1b06c1fa581b2575f57d34cd35f5d234cd37357d34cd35e9cb6b8d300802214850080271c857107e1b06c3f9c37086c4f87e34cd31e1c36b8d31f8811b2561f94b1b07d2514a6a86c1e148241471f87e34cd31f94b34cd34f87e34cd31e13b6b8d34f87e1b06c1e1c34e86c0080234cd30080234e22008028ecd3008025ce220080234cd3008024c6330080259136008024c535008028c8da008025ce220080235d0800802355375f63434cd35f58e34e22008022148500802538851f87e1b06c1f94b1b06c4f87e1b06c1e13b4e86c0080234d340080234e4e0080234e450080234d0a00802415040080234de961e5534cd362a544c65165d8734cd36599558d315f57e36a505f58c34cd866d8393cda66982598dd5f65334d345f65234e4e5f59434e455f57d34d0a7558f91d086698e5cd375f57d368da5f5d634cd32c64a34cd32d6494c6511f88136a501f8bf34cd84009393cda3f891598dd1fa4034d341fa3f34e4e0080221485008023024d008022fa4c00802214bc0080292cbe00802574c72c64a1b06c2d6492b6483ccb134cd33c4f058d31588cd91d083f8cb5cd371f87e368da1f96934cd3008022148500802404c000802918f9008025b92f3ccb11b06c3c4f03bcad5f600415045f57d34de95f5d334cdc5f5d634db51f8ec34e451f87e34d0a00802214c300802216441f881202431f8bf1b07d40093908803f8913f48f008022164100802214fb1fa401b0b61fa3f1b23e1f8ec1b23d1f87e1b0ea588cd8f0e63f8cb57cca1f87e200801f9691b06c1f9dc415041f87e34de91f95334cdc1f96934db5008023b8ed00802215de1f9dc384e01f87e1b1db1f9531b0891f9691b15200802344dc008026b9b50080234cd30080234cdd0080234cdc0080234db5008028b0d300802598dd0080234dc80080234db6008025913600802819b500802591360080234db500802858d300802356220080234cd3008028b4d3008028862000802354d40080234536008026b9b50080256dc800802355b60080234cd30080234e1f00802344d00080234dad00802858d3008023561500802344d0008026b9ad5f5d334d365f60b34db5756348ecd36698e5ce221fa1434cd31f8cb34e221f95334d361f9c334db558a148ecd33f8cb5ce220080221485008022161e008028e885008025ba1e1fa141b06c1f8cb1b213735d3344dc5ea0b6b9b55f58334cd35f58234cdd1f9531b0c51f9c31b15258a148e46c3f8cb57e135f57d34cd35f58c34cd361e3834cd3629894c63361d8d591366298a4c5356218734cd3619954c9311f87e34cd31f8bf34cd35f57e368d95f5d234cd8756348c8da6698e5ce22831d35913666a0b819b55f5d3591365f57d34db55f18f35d085e98e355375f57d368da5f58c34cd38dd7d34cd38da358b4d35f234858d35e98e35622735d3345365ea0b6b9b55f17b886205e979354d45f62434cd35f5ce34e1f5f5cc344d05f57d34dad2c62f34cd32d4b44c6332c4c6591362d4b54c5351f87e1b06c1f8bf1b06c1f881368d91f94b34cd858a148c8da3f8cb5ce2271153591363f9c3819b50080221485008023023100802408cf00802300ce008028c0be008025ba1e2c62f1b06c2d4b42b62e2c4c63c8c52d4b52b4c42c8b134cd32c0f04c9311f0cd35d081e0cb355371f87e368da1f8bf34cd38687e34cd3866188b4d3008022ecf9008022e52f2c8b11b06c2c0f02b8ad0080234d740080234d370080234d360080234db500802344dc008027fdbb008027f5fc008027ed060080234cd300802291fe00802279f90080234db5008027e09e00802598dd008027e9040080234de90080234d740080234d0600802590dc00802701b50080234d040080234de9008027a1740080241d0600802590dc00802819b500802725c8008025cdb6008025913600802291bb008026f4d300802378dd00802344dc008026f1bb008022789e0080234cd3008026e1b700802355b60080234cd300802291ba0080234cd300802290a400802279b40080234cd8008026cc9e00802379b20080234d340080234dc10080234cd300802700d3008025d574008025cd37008025913600802270db00802284a50080234cd80080259ca100802598dd00802345360080234db50080234cd30080234cd30080234db10080234db000802345af008026b9ad0080234d5c0080234cd80080256d5a00802355590080234cd3008022609c008024e0ab008023553700802284a10080234cd35f5d334cdc5f60b34db566d838b0d366982598dd5f5d434dc85f58e34db64f953344dc1e1c36b9b51f89334cd31f89134cdd1f95334cdc1f9c334db5400938b0d33f891598dd1f95734dc81f8cb34db60080220c9600802539584f9531a4891e1c34e952008022148500802214c700802214960080221558008028ac8500802574c71f8931b06c1f8911b08f5f57d284a15f5d634cd35f58f34d745f58e34d378aa09344dc8a6287fdbb5f5d334d365f57d34db54922734cd348a26291fe00802215c500802215a71f9531b0891f9c31b152400938946c3f8913f48f1f9571b1be1f8cb1b1541f87e284a11f96934cd31f8cd34d741f8cb34d375f1d456dc85e98e355b65f57e34d5c5f5d234cd85f224858d35e97935615735cc344d05e9cb6b9ad1f953591361f87e34db500802408cf0080271d581f8812007f1f94b1b07d58a1488c803f8cb57e13711533c8c53f9c37095200802408cf00802215581f9533c8c51f87e1b1521f214858d31e0cb356224f953345361e1c36b9b51f07b886201e077354d41fa0534cd31f94034e1f1f93d344d01f87e34dad1f0cd1e8e61e0cb1d8ca0080283c85008022e61e008022148500802874851f87e200801f8bf1b06c008028721b008022e4b88687e1b06c8661885c6c1f15756dc81e0cb355b61f88134d5c1f94b34cd81f205858d31e077356154f93d344d01e13b6b9ad0080220ccf00802539581f2148106c1e0cb1da1300802515c5008022e5a74f9531a4c51e1c34e952008022148500802216120080220c82008022154d1f07b846101e0771d8750080283c85008022e60e1fa051b06c1f9401b20d1f93d1a4681f87e1b1395f57e284a55f5d234cd8831d3590dc66a0b819b5755d4725c86698e5cdb6492095913648922291bb611836f4d35e982378dd82a09344dc47a086f1bb4911f34cd348a07291ba4912434cd348922290a41f881284a51f94b34cd871153590dc3f9c3819b51f1574b1be1e0cb1d9540080220c82008025394d1f8811b12e1f94b1b07d1f2058106c1e0771da034f93d1a4681e13b4e9390080234d34008024c56500802590dc0080258d35008023690b0080234d0a00802425080080241d06008024150400802270a60080234cd3008024c5310080234536008024c53500802368da0080234cd30080237cda00802378dd0080234d34008024c5330080234cd3008024c93100802368d90080234cd80080235cd600802354d40080234cd3008022709c00802344dc00802260db00802284a100802290a4008022b0ab008022a8a90080234cd300802270d200802344d0008022709700802284a500802290a300802288a1008022809f008022789e008022709c008022a0a700802270a600802198660080219064008022789d008022709b00802268990080226097008021986500802190630080218861008021805f008021785e0080216c5b008021745c0080216c5a809927f5fc805907ed065f6007e9045f57d34de95f5d3279f95f5d634db566d837e09e66982598dd5f59234d745f59034d06761d3590dc75dd6701b55f60034d045f57d34de964d927a1746459041d067cda5344dc7c9f17fdbb1f95334d361f87e34db5109ec34cd30fdeb291fe008022156f008022152f1f87e0e0381f9691b06c00802214cf00802215581f8cd1b1601f8cb1b0ca798e87f5fc78ce47ed061f9dc7e9041f87e34de91f953279f91f96934db5400937e09e3f891598dd1f8e834d741f8e434d065ad53590dc5a969701b50080220c96008027ddab008027d9f5008027d0f77cda51a4897c9f17c1a20080221485008021cdef1f9531b0c51f87e1b15200802129ee0080221558008027b44a00802574c7109ec1b06c0fdeb0f5ea1f9dc34d041f87e34de93a4e87a174394e441d060080279ced00802215de798e8795e478ce4788e21f9dc784e01f87e1b1db008022156f00802214f70080240896008025c5581f9530a5e01f9691b1524009377c293f8913f48f00802214ed00802215de008027756f008023e0f71f8e81b1601f8e41b0e25ad533c8895a9695a1521f9dc1b0e01f87e1b1db3a4e876960394e438ce25f57d2789e5f58c34cd35f5d934d345f5ce34dc17617d34cd375dd6700d37558f5d5746698e5cd3747181591365d976270db5f57d2789e5f57d34cd35f1d46e1b75e98e355b65f5d3345365f57d34db55f57e279b45f5d234cd8611d16cc9e5e9d0379b25f5cf34db15f5ce34db0735cc345af5e9cb6b9ad5f57d34cd35f57d34cd34611c34cd36017f2609c5f57e34d5c5f57d34cd85f1ca56d5a5e9793555958957725c83f8cb5cdb6109a5591360fc3f291bb00802408960080271d581f8810e0401f94b1b07d00802719c5008025b9a7711533c8893f9c3709521f87e2789e1f8bf34cd31f96d34d341f94034dc15ac7e34cd35a969700d300802408cf008021cdab589576fdbe3f8cb57d54109a53c8c50fc3f0f5a2250936f4d31e091378dd699a5344dc0dda46f1bb1083a34cd30fd9d291ba1084234cd30fc3f290a4008026e48500802320c71f87e2789e1f87e34cd31f1576e1b71e0cb355b61f953345361f87e34db51f881279b41f94b34cd82514a6cc9e1e148379b21f94234db11f94034db04f93d345af1e13b6b9ad0080220c96008026b1ab250936a86c1e0912408f008021284a0080221485008026a5a8008022e5a7699a51a4890dda468da20080221485008021cda10080221485008021cc7300802129a000802214bc0080267c4a008023219e1083a1b06c0fd9d0f59c108421b06c0fc3f0f43d5f57e284a55f58c34cd866d8359ca166982598dd61d9934d34629984c56565d8d590dc6599558d355f5943690b5f57d34d0a64d92425086459041d0647125415045d976270a65f18f4e0ab5e98e3553761d8734cd36298a4c53161d8d345366298a4c5355f57d284a15f58c34cd35f57d284a15f57d34cd361d8b34d34629894c5336218734cd3619854c9315f57d368da5f57d34cd36118337cda5e982378dd4711c34cd35d9762709c46181344dc6017f260db5f57e368d95f57d34cd85f17b35cd65e979354d44717834cd35d977270d247117344d05d97627097588cd5d5743f8cb5cd370ac8a5913619c67270db00802214c300802215720080221485008025c4851f87e0a4291f8bf1b06c008025c16f008025b92f1f96d1b0b61f9401b16c5ac7e1b06c5a9695a06c1f881284a51f8bf34cd84009359ca13f891598dd2c4f634d342d4f54c5653ccc6590dc3c4f058d3500802408cf0080212095588cd585603f8cb57cca008021c07400802214bc008025787000802574c70ac8a3c8c519c67094861f87e34cd31f87e34cd308c2b34cd3220872609c1f88134d5c1f87e34cd81f12d56d5a1e077355590080220ccf00802215581f87e0a4291f87e1b06c1f157559551e0cb1d954008022148500802214851f9531a4c51f87e1b152008022155100802215500080220d4f008025394d1f8810a54c1f94b1b07d2514a524291e14824147008022154600802214bc0080251544008022e5431f9421b1411f9401b13f4f93d1a53c1e13b4e9391f0cd4e0ab1e0cb355372c4b134cd32d4b54c5312c4c6345362d4b54c5351f87e284a11f8bf34cd31f87e284a11f87e34cd32c4b734d342d4b44c5332c8b134cd32c0af4c931008022148500802110481f87e1b06c1f87e1b06c008024c08d008022e52f08c2b1b06c22087074251f8811b12e1f87e1b07d1f12d4b12b1e0771d92a008021c070008022148549124284a148922290a44a5282b0ab49d262a8a94711c2789e4691a2709c471252a0a74691a270a649123284a548921290a34811f288a14791d2809f4711b2789d469192709b461172689945915260974511419866449121906445113198654491219063445101886143d0e1805f4350d1785e0080216c5b4350c1745c0080216c5a1f8ec3690b1f87e34d0a3a4e842508394e441d060ac4e4150419c67270a600802214c30080230103008024089600802404ce1f8810e0401f8bf1b07d400933fc383f8913f48f008022f8fc00802214fb008023e8f9008023e0f72c4f61b0b62d4f52b4f43ccc63c8893c4f03bcc4008023b8ed00802120571f8ec200eb1f87e1b0ea3a4e839ce6394e438ce20ac4e384e019c670944b1f87e368da1f87e34cd32509337cda1e091378dd0ac2b34cd319c672709c08c8a344dc22087260db1f881368d91f87e34cd81f07b35cd61e077354d40ac6d34cd319c6b270d20ac22344d019c6727097008022148500802300c00080220ccf00802300ce1f0cd330531e0cb1d8ca008022f8be008022148500802324be00802320c72c4b11b06c2d4b52b4ad2c4c61a4c52d4b52b4c400802214c300802300c2008022148500802304c01f87e0e0381f8bf1b06c1f87e0e0381f87e1b06c008022f8bd00802214bc008022ecba008022e4b82c4b71b0b62d4b42b4b32c8b11b06c2c0af2b8ad10842284a10fc3f290a4158552b0ab148512a8a90ac2b2789e09c272709c0ac4e2a0a709c27270a610841284a50fc3e290a30ec3a288a10dc362809f0ac2a2789d09c262709b08c222689907c1e26097008022148500802120480080220c9600802110951f87e200801f87e1b06c25093248801e0912408f008021c070008021cc73008022388d008022308b0ac2b1b06c19c670942508c8a1a4892208707486008022148500802120840080220c8200802120431f8812007f1f87e1b07d1f07b1e8791e0771d875008021c074008021cc72008021c470008021bc6e0ac6d1b06c19c6b0946a0ac221a46819c670941c058161986604812190640581519865048121906303c0e1886102c0a1805f018061785e0080216c5b018051745c0080216c5a008021284a008021204800802164580080212057108420e0380fc3f0f43d1585515053148511404f008020cc33008020c4310ac2b0a42909c27094250ac4e1344c09c270944b0080212849008021204700802118450080211043108410e0400fc3e0f43c0ec3a0e4380dc360d434008020cc32008020c430008020bc2e008020b42c0ac2a0a42809c260942408c220842007c1e0741c058160501404812044110080206c1b0080206018008020681900802060170581505013048120441003c0e0340c02c0a02408008020080200802008020180601c07008020040101805010030080200400⟩)
    (lowerCover 2 158 ⟨6, 0x9942a97d9d36d697dc674d32aa48e2860d296e9a5f7dc719d34c707d9719a74d34d29a677df7dc666a6975c65951f40f374d36d74d2fce9a5f70a65f7dc719a29a7271965e7f1c2fbadb2baa9a657e470e7198df899860a279a57d371b71979d31968961759551340e3cd49130a2c9207184143081dc0⟩ ⟨10, 0x2559464d926448fe3a8de338be2c8a62688e1d862148420c82204801fc7e5f37bdea79de1771d6745cb721c5705bd6e9b56c9af6b1a968d9e66d996599263d8d62987611805f5775cd705b96b59d645815c5615554d4f52d455013c4e5344c52b49d2347d1a4591042d05408ff3f4f93d4f03b0e9398e1370d8354d2340cf32cc5300bc2e8b62ccb02b8ab29ca12749b25c932408b218821f4791cc6f1a8641845c160531404c12446110430f83a0d4320b4280942207819058120400f0300901c0400c0100400⟩ ⟨9, 0xc6421b4d2bb3c164aab5261085cf263219086f762ecf4782eba16a712990a25116e439b89348b6db2d84843e188585bdcf30a7a9ce12f438439f8e36f3711efb6eb6db29484214dc61421bcda69829e4ac273c174b255809cc38193916ca418821c0a21688b99b90876b350e852f94c9842173196286421be1ed342c1578ad3f9e44abb561e8f05d80ae14c76398554a753916c3f045ba8ce87009445c0dc7fb99b8e36e24d22db6c25120f7689e56a9f3894c84f5651cde8c83843d98857f39932fc71b69389a47bedb6d94da51fee04cbe196f169a159a8537185eec73cbd900eb689e5ea7e39bd0f87063210d23b77b4cd0ed66b0d06812faf0f25613ba59473799edcec8382ecf055123a9a2545c1cc3819391483e185b9c0a2167f38132fd6fb71b49748b6db296483e9ac9c4ca551af96eb5536946e24d228f6db6120c658a11046f78b30d0bc569dcbc4512b295444182d4842e04b214e4116aed58782e919d6c72a11570a62e1108015529c8b6430fadd465a208f82484369a5decc343b996c342998c2e93f11060b54f94c843f739f0822d3c164aaea6395138994aa4d189b4c251248b4d25d228f4b2411c8d46229168944210de6d1eac1066b3419078af43208d462429b8c25f57200f25e1989d547e18130842e549f54e7c169e0ba59192acee572a13c62732e0b032a43d9c8b62b0c1c0b4290b210d23b419a0c8631d208ce62300dd02663097d447a2811850792b09c4aa12511060200894c984208280ea492187d3c48208b43a0f3c15448772a13c9c233987032154e9c48e3f0b9c8a418381442c121e8ec723c1d0e06e361a9186828130388a3313894883010070164217024862f0f86c144116874340819090443111884802c0c8547e2a0b84c062b0c0507c290b0481c0d060441607080240a0a0303c10040100c0200⟩ ⟨8, 0x5c8d5b48338d3148338531305c9a5b48339a314833983130014701940147016e019d014897475b949247319401350193922c319101470186019a01487b477a6e5c9d5b485f475e6e339d314801350165019c01415f2c5e5d0147019490478f86339b31305c9a5b4897475b9480477f86339a31480135018201990141802c7f7e01470194014701830147018e018d0148924731943398313001350193922c319197475b94014701750137018601840167014701837c705b6f87475b839647958e924731946470316f7747318301350193922c31915c8d5b487d475b7590378f868a47898e0135017964633162772c3176338d31486a4731750135018c018b01418a2c8988014701750170016f0147016e016801670147016601540153014701360149014874845b6787475b8380377f860135016d338531306a2c316951843167774731830125018201810160801c7f7e5c495b487d475b757c705b6f7b477a6e013501795178314f772c3176334931486a4731750147014601390138013701360129012801270126011901180117011674685b677347726671545b53564755366470316f5f475e6e0135016d33323130016c016b6a2c3169516831674c474b660135016564633162016101605f2c5e5d5c495b485a4759465839573856375536455431531d471b36013501525150314f014e014d4c2c4b4a334931482d472b460135012445443143014201411d2c1b1a40293f283e273d263c193b183a170116233921381d371b360135013433323130012f012e2d2c2b2a132911280d270b260125012423222120011f011e1d1c1b1a07190518031701160115011413121110010f010e0d0c0b0a01090108070605040101010103020100⟩)
    [[]] (by
      unfold Machine.forward Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel) (by
      unfold Machine.backward Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (n): (Ex (Ey (Ez ((((n=x+y+z) & (GE[x]=@1)) & (GE[y]=@1)) & (GE[z]=@1)))))
def m9 := table 1 0x15 ⟨3, 0x924b2c688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m9_spec : m9.Recognizes (fun v => (∃ x_x : Nat, (∃ x_y : Nat, (∃ x_z : Nat, ((((v 0 = x_x + x_y + x_z) ∧ (wordGE.get (x_x) = 1)) ∧ (wordGE.get (x_y) = 1)) ∧ (wordGE.get (x_z) = 1)))))) :=
  m8_spec.project m9
    (pairCover 2 76 ⟨6, 0x182db5d332b2531c12bee207b58b2b5aaa643a38a1810a279a57db71e74c65a1981570965544d038f3774b744c28b2772371c61050f7081dc0⟩ ⟨3, 0x92492492492492492492492492492492d92d965b25b25b23693691240⟩ ⟨7, 0x250c91924f493c24d492c24ac93524d493524b49354ea13a384d60ac4ed93b524d494424d89355cb4b2c24d492a24b492c96e8f9e94dc91b24ac92a84b60ac24e891e24dc91b76e9c9e8eae3b58ed63b55cd4b2c4ecd3a34ead3b524a4925250c9295c8cb1524a49348eb63b592d64448eda3b57ed632a4ed53b54f153a324a49294eb53b562d584424a49194e8d3a32498929250c91984b60ac25009117eadf2a24f493c76e9c9e70dc91b4ed93b548d512a24a49344ecd3a324c8929628d82f24489125cb4b2c244891248ac72a24a49194ea13a32498925488d10d28509124280f9e28509123a7091b2868919305cb15284c911203c70d183050a182c509101c30508100810608080⟩)
    (lowerCover 1 14 ⟨3, 0x24924b2c688⟩ ⟨5, 0x62d48bdac520c520820⟩ ⟨6, 0x71b7ca7dc3a07db41940e3cd48a244143040⟩ ⟨4, 0xc8d8b886c888b88a988476543210⟩)
    [[]] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem query_spec : m9.Recognizes (fun v_ =>
    ∃ x : Nat, ∃ y : Nat, ∃ z : Nat, ((v_ 0 = x + y + z ∧ wordGE.get (x) = 1) ∧ wordGE.get (y) = 1) ∧ wordGE.get (z) = 1) := by
  intro w
  walnut_query m9_spec w

end Examples.SumData.GE

-- https://cs.uwaterloo.ca/~shallit/Papers/thm7.txt
-- Generated by WalnutLean. The proof obligations are checked by the Lean kernel.
-- Query: ~(E x,y (n=x+y)&(OV[x]=@1)&(OV[y]=@1))
namespace Examples.SumData.OV
open WalnutLean


def wordOV : Binary where
  start := 0
  step q b := Packed.get ⟨3, 0x12324688⟩ (2*q+b)
  output := Packed.get ⟨1, 0x5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordOV_padded : wordOV.Padded := by rfl

-- (y, x, n): (n=x+y)
def m0 := table 3 0x1 ⟨2, 0xaaaa6a1681a8⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m0_spec : m0.Recognizes (fun v => (v 2 = v 1 + v 0)) :=
  by
  have h := (Linear.recognizes (n := 3) .eq [(0, -1), (1, -1), (2, 1)] (0)).transfer m0
    (pairCover 3 9 ⟨4, 0x876015234⟩ ⟨2, 0x2aa68⟩ ⟨4, 0x888888888888888878886778555555555555555536670336555455554221544210032110⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (x): (OV[x]=@1)
def m1 := table 1 0x5 ⟨3, 0x12324688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m1_spec : m1.Recognizes (fun v => (wordOV.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordOV_padded 0 1).transfer m1
    (pairCover 1 5 ⟨3, 0x4688⟩ ⟨3, 0x4688⟩ ⟨3, 0x12324688⟩) (by decide +kernel)

-- (y, x, n): ((n=x+y) & (OV[x]=@1))
def m2 := table 3 0x11 ⟨4, 0xaaaaaaaa5aaa455aa445aaa43aaa239aa289aaa89aaa899aa889aaa87aaa675aa645aaa43aaa231aa201aaa0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m2_spec : m2.Recognizes (fun v => ((v 2 = v 1 + v 0) ∧ (wordOV.get (v 1) = 1))) :=
  (m0_spec.inter (m1_spec.reindex (m := 3) (@Fin.cases 0 (fun _ => Fin 3) 1 (Fin.elim0)))).transfer m2
    (tripleCover 3 15 ⟨2, 0x11846868⟩ ⟨3, 0x1238d22d1040⟩ ⟨4, 0x987a6543aa21aa0⟩ ⟨4, 0x955589955889555872bb47eb5555555524de22bdebbbdeebbddebbbdc655ac9522bb22bbbbbbbbbb6a89665872114731665566552211221124032210⟩) (by decide +kernel)

-- (y): (OV[y]=@1)
def m3 := table 1 0x5 ⟨3, 0x12324688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m3_spec : m3.Recognizes (fun v => (wordOV.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordOV_padded 0 1).transfer m3
    (pairCover 1 5 ⟨3, 0x4688⟩ ⟨3, 0x4688⟩ ⟨3, 0x12324688⟩) (by decide +kernel)

-- (y, x, n): (((n=x+y) & (OV[x]=@1)) & (OV[y]=@1))
def m4 := table 3 0x10901 ⟨6, 0x8a28a28a28a24628a24114628904118a28905228a24944628924118a28908a28a28a23228a22cc8a288b5628a24d15628904d18a28908a28a28898a28888898a28881e28a219f6e289e6a18a28a06e28a26a16e27e28a279f8628a06a18a28a089e8218a28a08628a28218628a08218a28a01e28a219f1621e28a21846e289e0dd8a289c7e28a279f76289e71d8a289c8826998a28986e28a26996e28986998a28985e28a25945628924d18a28908a28a28a23e28a28a288e8a28a234c8a288b88a8898a28881e28a21841628820c18a2880⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m4_spec : m4.Recognizes (fun v => (((v 2 = v 1 + v 0) ∧ (wordOV.get (v 1) = 1)) ∧ (wordOV.get (v 0) = 1))) :=
  (m2_spec.inter (m3_spec.reindex (m := 3) (@Fin.cases 0 (fun _ => Fin 3) 0 (Fin.elim0)))).transfer m4
    (tripleCover 3 55 ⟨4, 0x9897898989865432107675645476753231a645420103231aa201aa0⟩ ⟨3, 0x1238d224092492369a69120b69c0404d2241681008⟩ ⟨6, 0x218228a28a26da6588a289f79d7175945524d142288e8a28a23e22a224888d30b1c61058a2083062880⟩ ⟨6, 0x78618675e78619d75e18619d6540544aa6545861863d6c460694aa054069a94514a6aa94529a6a5145298461c67de8461dd7de1c61dd64204249164205049104205018fc311861b0c46186c31c461b0c311861b08861868227861a075e18619d5861863d634618f30d18618c2d40542a8bd4067bb6054075a145149e8d94bd4054bb6bd4527d76514535075bb6054075d94514d76d94535d765145356061c65d6d061cfcb11c61f02c2042289bc2d061c6cb1d067140546f365406b4aa054069cd4514af3a942d40542a8214186186186186045bad04206c1f0cb11c61f0bc2042badbc206cbad04206c52ba6a514529067126054065a145149e89945279665145259061c68e28461e07de1c61dd7020426da6426061c65d65460540540540545145145145140534910420501cf38d1c61cc2c20422892020420420420421c61c61c61c6045103042040⟩) (by decide +kernel)

-- (x, n): (Ey (((n=x+y) & (OV[x]=@1)) & (OV[y]=@1)))
def m5 := table 2 0xa008089 ⟨6, 0x8208206d06db6db6db3db80f39e39e79e79e71071b38b38b4e04133d020f1c88071a069839f39e6207d831e81d1a015879f79e75e81d71b71b80481949b80f8198191996830978166205d859781656051349044f38d38b30b80a248807184143081800⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m5_spec : m5.Recognizes (fun v => (∃ x_y : Nat, (((v 1 = v 0 + x_y) ∧ (wordOV.get (v 0) = 1)) ∧ (wordOV.get (x_y) = 1)))) :=
  m4_spec.project m5
    (pairCover 3 82 ⟨6, 0x4944112cc89a8608608a28867e28a26e289a66260375e7de71d7175945628a28a24934508a288e88f8a28a22a226220d3222c78a21841628a2083062880⟩ ⟨6, 0x71c6db65971f7de79d7de75a69b65a6185d75d658d34e38c2cb2955144d551334e49040f4904513ca30b2892482071c41050c61841450c3042081060000⟩ ⟨7, 0x4cd24474c9a248669a24468ce3c4892244789122488f12244911e3c44cd18b04c98d316698d1a68cd81a4c9a2444c9a244813d223810204f9d010209f3a740813e7ce810204f9d020409f3a7403a8a7ce0408ea281010208102040810204081020403a760400408e9d9745223972e04fa12d020a342740891224489122444c98d1a4c98d1a972d020972e04056a0102488d5a850a010240814283a750202c58e9d3a892232c58ea23a750202c54e9d2850b160408a14284cb150408a1304089110409fcd040860c040a63f97467ce972e04fa12e040a34274042967ce0408ea2040a6cc0409fcd0409fbf040a63f1a366cc7cf840f1c341028505ebc4cd25494c9a248669a2c568ce3c47af01029525ebc1a341027cf9e3c4c9a2c54c9a24478f01028b15e3c040860c0409fbf972e040972e04036ca447040a1c6892254989122488f122c5911e3c4871a447040a1c6366e244040a1c389122c589122441a341022041e3c1c341021629ebc870e244040a1c31c35fbf850448842860400408e9d0409fbf0409fbf1a35fbf7cf84080c19dbb0409c380c15d390409c3778f010276ede3c7af010274e5ebc70e1dbb0409c3870ddd390409c374cd1b354c98d3166993a768cd81a42850203e7ce9d36c98b00408caf5ca81025ab15a854a810252a54284c993a74c98d1a42952233e7cea242850203e78e9d366cd1a0408e19366cd1a0408c991a3460c20404083060b160408a14305cb150408a131a34911204040f1c3460c1628488040810204081020c1838704080810c142030408080⟩)
    (lowerCover 2 33 ⟨6, 0x1c7de75b65a61759551334e49044f30b289207184143081800⟩ ⟨6, 0xc6fb6baa89a48e181f75c6985d551349038d30b2881840c1040⟩ ⟨6, 0x144a16a182045030b7c66da6585d65157437de49344e41e75c70f28920734c1842c5083040⟩ ⟨6, 0x49e49e71071c71c71c39c04e79e79e48c48c81081c50141439024e2090481c169949f49e6417d904605b81c81c35e05d79f79e1c115975e05d45c04e05b05b1db6840d80576416195d805758155449348c4503ce34c04b2890481c61440410410c2040⟩)
    [[]] (by decide +kernel) (by decide +kernel)

-- (n): (Ex (Ey (((n=x+y) & (OV[x]=@1)) & (OV[y]=@1))))
def m6 := table 1 0x95 ⟨3, 0xd7a924d6c688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m6_spec : m6.Recognizes (fun v => (∃ x_x : Nat, (∃ x_y : Nat, (((v 0 = x_x + x_y) ∧ (wordOV.get (x_x) = 1)) ∧ (wordOV.get (x_y) = 1))))) :=
  m5_spec.project m6
    (pairCover 2 85 ⟨6, 0x1d7dd7d771e79550b2483d020f4d04d34081c669839c6dc6e011970c7c561e7526c665a0c25d86205975958144ce34e49044f30b80a8092201c61050e0081800⟩ ⟨3, 0x6d6cbac93ffd2e949274a7e97ea4924924926dadb66d6ed6d92d91b693691240⟩ ⟨7, 0x8edc5446f19ab524a479252fd4a924fdf1272b1cac6eddab552a54a9503d32d72bdcac1e9c7a7488d01f446cf21a9390529d4e6cd428282da5347ab446e8a19b4562c42817ad5a3d7ad58bd62c5a3e82d3b4079d386cd199e518a93281fc062a58a93138b4d9d3a6cd2d35cac9b3562c366d020305cb102c41cca72b1cac54a479252fd4a954fc992803dfc052a54a924a479260b07ab58b162c983e5c07329cca62fd8a9612878e93205098f1a2c486d2141803dfc01e3c78f7af87bd24fdf127af87bd78d1dba68d050a72bdcac5a3d7ad70ddb3568cc53262a58a960b07ab58bd62c503d72d56b07ab54a47921e9c7a71e3c78f509d325366d020488d01f446cf21408078f3e7879d386cd19305cb102a50992224078e1a3450a182c509101c30508100810608080⟩)
    (lowerCover 1 16 ⟨3, 0xb27524d6c688⟩ ⟨6, 0x2489f7195d54d138c288183040⟩ ⟨5, 0xe5b9bb6ed27a4da3b8ec3f4f7a8ad4b4acf498e518820⟩ ⟨4, 0xaaaa9876feeed444cbaa988876543210⟩)
    [[]] (by decide +kernel) (by decide +kernel)

-- (n): (~(Ex (Ey (((n=x+y) & (OV[x]=@1)) & (OV[y]=@1)))))
def m7 := table 1 0x3a ⟨3, 0xfeccbfb27688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m7_spec : m7.Recognizes (fun v => (¬ (∃ x_x : Nat, (∃ x_y : Nat, (((v 0 = x_x + x_y) ∧ (wordOV.get (x_x) = 1)) ∧ (wordOV.get (x_y) = 1)))))) :=
  m6_spec.compl.transfer m7
    (pairCover 1 8 ⟨3, 0xfac688⟩ ⟨3, 0xd67688⟩ ⟨3, 0xd7a924d6c688⟩) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem query_spec : m7.Recognizes (fun v_ =>
    ¬ (∃ x : Nat, ∃ y : Nat, (v_ 0 = x + y ∧ wordOV.get (x) = 1) ∧ wordOV.get (y) = 1)) := by
  intro w
  walnut_query m7_spec w

end Examples.SumData.OV

-- https://cs.uwaterloo.ca/~shallit/Papers/thm9.txt
-- Generated by WalnutLean. The proof obligations are checked by the Lean kernel.
-- Query: E x,y (n=x+y)&(LT[x]=@1)&(LT[y]=@1)
namespace Examples.SumData.LT
open WalnutLean


def wordLT : Binary where
  start := 0
  step q b := Packed.get ⟨3, 0x2464c688⟩ (2*q+b)
  output := Packed.get ⟨1, 0xb⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordLT_padded : wordLT.Padded := by rfl

-- (y, x, n): (n=x+y)
def m0 := table 3 0x1 ⟨2, 0xaaaa6a1681a8⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m0_spec : m0.Recognizes (fun v => (v 2 = v 1 + v 0)) :=
  by
  have h := (Linear.recognizes (n := 3) .eq [(0, -1), (1, -1), (2, 1)] (0)).transfer m0
    (pairCover 3 9 ⟨4, 0x876015234⟩ ⟨2, 0x2aa68⟩ ⟨4, 0x888888888888888878886778555555555555555536670336555455554221544210032110⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (x): (LT[x]=@1)
def m1 := table 1 0xb ⟨3, 0x2464c688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m1_spec : m1.Recognizes (fun v => (wordLT.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordLT_padded 0 1).transfer m1
    (pairCover 1 5 ⟨3, 0x4688⟩ ⟨3, 0x4688⟩ ⟨3, 0x2464c688⟩) (by decide +kernel)

-- (y, x, n): ((n=x+y) & (LT[x]=@1))
def m2 := table 3 0x45 ⟨4, 0x888888887888673886238882388823888288888878886758864588843888231882018880⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m2_spec : m2.Recognizes (fun v => ((v 2 = v 1 + v 0) ∧ (wordLT.get (v 1) = 1))) :=
  (m0_spec.inter (m1_spec.reindex (m := 3) (@Fin.cases 0 (fun _ => Fin 3) 1 (Fin.elim0)))).transfer m2
    (tripleCover 3 15 ⟨2, 0x11846868⟩ ⟨3, 0x1238d22d1040⟩ ⟨4, 0x887865438821880⟩ ⟨4, 0xebbbdeebbddebbbdc622ac72bbbbbbbb6a47662472bb47eb24de22bdc655ac956622662222bb22bb6a89665872114731665566552211221124032210⟩) (by decide +kernel)

-- (y): (LT[y]=@1)
def m3 := table 1 0xb ⟨3, 0x2464c688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m3_spec : m3.Recognizes (fun v => (wordLT.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordLT_padded 0 1).transfer m3
    (pairCover 1 5 ⟨3, 0x4688⟩ ⟨3, 0x4688⟩ ⟨3, 0x2464c688⟩) (by decide +kernel)

-- (y, x, n): (((n=x+y) & (LT[x]=@1)) & (LT[y]=@1))
def m4 := table 3 0x811244d ⟨5, 0xef7bdef7bde77bddc6bdec287ef7a6af7bda1fbd8f7bd874fde9bbdef7bdef4ddef7bd3f7bd377bde77bddc75dec30fef7bdaf7bda1e7d8f7bd875fde77bdde6bdede92ef7bdaf7bda4bbd8f7bd838fde99a5ef7a33f7bd374bdef47def7bdea8c4ef7a23f7bd313bde8bbdef7bde77bdde75dedf16ef7bdaf7bda4a7d8f7bd839fdef5acef7abeaba9ef7a83f7bd310bde8861ef7a0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m4_spec : m4.Recognizes (fun v => (((v 2 = v 1 + v 0) ∧ (wordLT.get (v 1) = 1)) ∧ (wordLT.get (v 0) = 1))) :=
  (m2_spec.inter (m3_spec.reindex (m := 3) (@Fin.cases 0 (fun _ => Fin 3) 0 (Fin.elim0)))).transfer m4
    (tripleCover 3 45 ⟨4, 0x765432107675645476753231864542010323188201880⟩ ⟨3, 0x492492369a69120b69c0404d2241681008⟩ ⟨5, 0x1def7bdef7bcde757c5bb1839f5a4a7d57528eb58b39885ef4430f7a0⟩ ⟨6, 0xb14514aeca1452b9e8514527a145149e8514527514514514b14514aeca9452ba6a514529a145149e89945279665145259011c18dc6011db5cb1c11ca7140546ec2d46011c15cb1c106b2a80540671ca1c11c11c12d40542a80540670540540549061c68e26061e05d61c61cf7020426da2c26061c65d61c69011c18dc8411db7d91c11d27140546ec6546011c15cb5415145145145140532890420451cf1c61c61c62c204228904204504204204206b4aa0540691ca3881c11c42d40542a82140671260540659061c68e28461e07de1c61dd7020426da6426061c65d65461c11c11c11c10540540540540534910420501cf38d1c61cc2c20422892020420420420421c61c61c61c6045103042040⟩) (by decide +kernel)

-- (x, n): (Ey (((n=x+y) & (LT[x]=@1)) & (LT[y]=@1)))
def m5 := table 2 0x137293da37 ⟨6, 0x9659658cc78d61078d9509658d379634465f34b64a9195e18cc5cd88c96586532594b96591b5d662578d7597113656656105cd54c5064654253653258d35d689396584f32034431f62579675b71294495a36564a2459421a51650a59656255d655351244f40e34b30a248947184143081940⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m5_spec : m5.Recognizes (fun v => (∃ x_y : Nat, (((v 1 = v 0 + x_y) ∧ (wordLT.get (v 0) = 1)) ∧ (wordLT.get (x_y) = 1)))) :=
  m4_spec.project m5
    (pairCover 3 96 ⟨5, 0x873b730eb35f2f35f7bdef771861f1850fdef7bde99a519cc51f379d77bdef7bdbe2dd8f7b073fb5a4a7def7bd5753d4359d59fbd310bdef4430f7a0⟩ ⟨6, 0x9249238608607e389f6a386089f79e75b6dd71965e69d6dc6513cf39140e2d85d75985d644f40e5534d45554d451248d30c28d2cc2892482071c41050c61841450c3042081065000⟩ ⟨7, 0xa570f9e8910e1cad48d1a9b3101ca548d1a8910e1c64c9cad8910e1ca571529891183038709117efe757ad492a59b319b0407060c8d16a4e3871b9b7efcc996cc96ad9b3101c0409cad04081024070d9b8d14e990409b9b040810264c96ad8910e1ca5492a58911830387060c7efe74e04096ad04081023870d9b7efcc99bb7e34562c68dbbd75fbf6ad2cd1a570f9e62c4e1ca36c1023468102b3441023e78102ad48d1a6ad101c9f54f9e0408102bb7e54962c5830bd760c16ad19b0bb75fbf62c68d10408d9b0408102a548d1a62c4e1ca34410234681029f3cd1a0408102bb760c162c5830a57152962c5830a36debc346a85ab34572e3e7ac503870911346a757ad492a56ad19b09f555290408102407060c3e7aa4e0408911040a1d36cc81029b3101c852e34581017be9109fbf8f01d2f40701028d1410264c81028910e1c8509fbf81017af38701027efc102a5492a562c5830a34572e346a8509f3d2a50408102387060c346a74e64c9cad62c4e1c5ef81025ab410274bc10272b41024c98d1a50a068d6cc96ad6ad101c64c96ad62c4e1c5ebc1025ab41024cacf9e50a068d4e98d1a488c70d40701023e78102387010234681026cc81029b319b0852e54981010a1910a0c18f0112140701028d14e9964c81028911830040860c040a1c3850a0c181010a138701027efcc9930608100408306305c58a04083051a3410220401021c3410216281020c1810204081020c1410204081025ef9ebc5ab563b74bd72e72b5c2c4c992a550a10a13871b9b3468c996cc81026ad19b064c810262c58305ebd72e5ab562c4cad52950a10a14e992a5488d1214070d9b3e78e993870d9b3468c991a3460c20404083060b160408a14305cb150408a131a34911204040f1c3460c1628488040810204081020c1838704080810c142030408080⟩)
    (lowerCover 2 38 ⟨6, 0x92386089f79a75b7196175913d03954d448d2cc289207184143081940⟩ ⟨6, 0x3ae36d32c6fb6caa89e592285f75c6985944d244f38d30b2881840c1040⟩ ⟨5, 0x390e5ea698ef35ee2b8c30f850fcde747334a628ef1c5a0e7d47494d4941dac3116510c20⟩ ⟨6, 0x90c7ce6547ce9117d73866a005404138d68b95a62304d04190c60e8c130184c04195c6176417ce75a6d63816819116178d532285104138632065460e58150148c4073813016417d704605e75c6cf38168b2850431c11410c104164161759551349140f38d30b2890481c61440410410c2040⟩)
    [[]] (by decide +kernel) (by decide +kernel)

-- (n): (Ex (Ey (((n=x+y) & (LT[x]=@1)) & (LT[y]=@1))))
def m6 := constant 1 true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m6_spec : m6.Recognizes (fun v => (∃ x_x : Nat, (∃ x_y : Nat, (((v 0 = x_x + x_y) ∧ (wordLT.get (x_x) = 1)) ∧ (wordLT.get (x_y) = 1))))) :=
  m5_spec.projectSuffix m6
    (pairCover 2 38 ⟨6, 0x92386089f79a75b7196175913d03954d448d2cc289207184143081940⟩ ⟨0, 0x0⟩ ⟨6, 0x90c7ce6547ce9117d73866a005404138d68b95a62304d04190c60e8c130184c04195c6176417ce75a6d63816819116178d532285104138632065460e58150148c4073813016417d704605e75c6cf38168b2850431c11410c104164161759551349140f38d30b2890481c61440410410c2040⟩)
    (suffixCover 1 4 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨7, 0x436088800⟩ ⟨6, 0x238607db6585923ce34c2ca10304079c6da6574cf38c1030408e181f6d961648f38d30a10304092179d7195d13ce30b144040⟩ ⟨2, 0x5359⟩)
    [[]] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem result (u_n : Nat) : (∃ x_x : Nat, (∃ x_y : Nat, (((u_n = x_x + x_y) ∧ (wordLT.get (x_x) = 1)) ∧ (wordLT.get (x_y) = 1)))) :=
  ofTrue m6_spec (@Fin.cases 0 (fun _ => Nat) u_n (Fin.elim0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem query (n : Nat) :
    ∃ x : Nat, ∃ y : Nat, (n = x + y ∧ wordLT.get (x) = 1) ∧ wordLT.get (y) = 1 := by
  walnut_query result n

end Examples.SumData.LT

-- https://cs.uwaterloo.ca/~shallit/Papers/thm15.txt
-- Generated by WalnutLean. The proof obligations are checked by the Lean kernel.
-- Query: E x,y,z (2*n=x+y+z)&(TB[x]=@1)&(TB[y]=@1)&(TB[z]=@1)
namespace Examples.SumData.TB
open WalnutLean


def wordTB : Binary where
  start := 0
  step q b := Packed.get ⟨3, 0xb6b84d688⟩ (2*q+b)
  output := Packed.get ⟨1, 0x5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordTB_padded : wordTB.Padded := by rfl

-- (z, y, x, n): (2*n=x+y+z)
def m0 := table 4 0x1 ⟨3, 0x92492492492464c3244030d992289092492492492464c3244030d9922890⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m0_spec : m0.Recognizes (fun v => (2 * v 3 = v 2 + v 1 + v 0)) :=
  by
  have h := (Linear.recognizes (n := 4) .eq [(0, -1), (1, -1), (2, -1), (3, 2)] (0)).transfer m0
    (pairCover 4 13 ⟨4, 0xbc9a012783456⟩ ⟨3, 0x4924919910⟩ ⟨4, 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbcbbbbbbba99c9ccbbbbbbbbbcbbbbbbb888888888888888888888888888888888888888888888888544a4aa910050554a99c9ccb544a4aa98887877688888888766363328887877632212110766363321005055432212110⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (x): (TB[x]=@1)
def m1 := table 1 0x5 ⟨3, 0xb6b84d688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m1_spec : m1.Recognizes (fun v => (wordTB.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordTB_padded 0 1).transfer m1
    (pairCover 1 6 ⟨3, 0x25688⟩ ⟨3, 0x25688⟩ ⟨3, 0x8e4a4c688⟩) (by decide +kernel)

-- (z, y, x, n): ((2*n=x+y+z) & (TB[x]=@1))
def m2 := table 4 0x101 ⟨5, 0xa5294a5294a5294a5294a5294a5294a52947d294a52947318fa5294a252ea52947d294a52947318fa5294a252ea5294a5294a5294a52948ce743d29484a5130c67a5290a084619cf4a5294118c3a52948ce743d29484a5130c67a5294a529419cf4a5294a5282a5294a5294a5294a5290a0846a5294a5294118c3a5294a5282a5294a5294a529463df45d2944b9cc435aba5289a294819cf40d294118c3014a1a5282a1080a5294a529463df45d2944b9cc435aba5289a2948a5294a5294a5294a529419cf40d294118c3014a1a5282a1080⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m2_spec : m2.Recognizes (fun v => ((2 * v 3 = v 2 + v 1 + v 0) ∧ (wordTB.get (v 2) = 1))) :=
  (m0_spec.inter (m1_spec.reindex (m := 4) (@Fin.cases 0 (fun _ => Fin 4) 2 (Fin.elim0)))).transfer m2
    (tripleCover 4 30 ⟨3, 0x869942421b2521206cc510⟩ ⟨3, 0x2492db656da45a4d1201200⟩ ⟨5, 0x2728c294a52947b98d59d2a452861943415080⟩ ⟨5, 0xa52945294ace3149a94abdad994633a5297535b2ce3149a94abdad994633a5297535b2a52945294ace314c5294bdad9b6738a5294a5294ce314c5294a5297a5ef6a5294a5294bdad9b6738a5297a5ef6a52945294aa52945294aa5294a5294a5294a5294ad6b521084df7b571084d739b41ceead6ba20c68df7b571084d739b41cee3b9c4c52941a107b673821084a52943b9c4c52945294a4a5298ce6a7a529ad6ba20c68ad6b52108421083a5ef621084a52941a107b673821083a5ef6ad6b521084ad6b52108421084a529421084a52946ca515c20f5294d4b18b8ce6a7a5296ca515c20f3b9c4288421a107018c521084108423b9c4288425294a4a5295294a4a5295294d4b18b5294a4a52921084108422108410842210831042021084108421a107018c52108310420⟩) (by decide +kernel)

-- (y): (TB[y]=@1)
def m3 := table 1 0x5 ⟨3, 0xb6b84d688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m3_spec : m3.Recognizes (fun v => (wordTB.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordTB_padded 0 1).transfer m3
    (pairCover 1 6 ⟨3, 0x25688⟩ ⟨3, 0x25688⟩ ⟨3, 0x8e4a4c688⟩) (by decide +kernel)

-- (z, y, x, n): (((2*n=x+y+z) & (TB[x]=@1)) & (TB[y]=@1))
def m4 := table 4 0x101010001 ⟨6, 0xfbefbefbefbefbefbefbefbefbefbefbefbefbefbefbeb2bfbefbefbeaa6fbefbefbefbefbefbefbeb2bfbefbefbeaa6fbeafefbefbefbe9acfbe95ffbefaafbe929fbefbefbefbefbefbefbe71ffbefbefbe65efbefbefbefbefbeafefbefbefbe9acfbe95ffbefaafbe929fbefbefbefbefbefbefbe71ffbefbefbe65efbefbefbefbefbefbeafefbefbefbe9ac8d7fbefbefaa8a8fbefbefbefbefbefbefbe517fbefbefbe456fbefbefbefbefbefbeafefbefbefbe9ac8d7fbefbefaa8a8fbefbefbefbefbefbefbe517fbefbefbe456fbefbefbefbef7ec3edfefbef3bbf3dba3ccfbefbefbefbef7ec3edfefbefbefb2fb92c6fbefbefbefbee7618ffbefbefbef8bfbefbecaffbe18ffbefbefbef8bfbe3ccfbefbefbe2c6fbefbefbef3bbf3dba3ccfbefb2fb92c6eb733efbefbee7618ffbefbefbef8bfbefbefbefbefbefbecf0fbe33efbecaffbe18ffbefbefbef8bfbefbefbefbefbefbefbefbefbe3ccfbefbefbe2c6fbefbefbefbefbefbefbefbefbefbefbeeb733efbefbee7618fe3514efbef8bfb410a3ccfbe3befbe2c6fbe285fbeeb733efbefbee7618fe3514efbefbefbefbe3ccfbe3befbefbefbef84fbefbefbefbefbefbef8bfb410afbefbefbefbe2c6fbe285fbefbefbef84fbefbefbefbefbecf0fbe33efbecafc6e18f0cdfbefadf8b0893cc37efbefbe2c6243fbefbecf0fbe33efbecafc6e18f0cdfbefbefbefbe3cc37efbefbefbef82fbefbefbefbefbefbefbefadf8b089fbefbefbefbe2c6243fbefbefbef82fbefbeb2b5fe7fefbeaa6a23a659e1fbefbefbefbefbefbe7fefbefbefbefbefbefbe5fefbefbefbefbefbefbeb2b5fe7fefbefbefa2fa4fa0fbefbefbefbefbefbe79c75bfbefbef99698fbe594fbe553fbef91fbe4903cc37e3befbe2c6243285201fbef82f841c0fbefbefbefbeaa6a23a659e1fbefa2fa4fa0fbefbe7fefbefbefbe79c75bfbefbef99698fbefbefbefbefbe5fefbefbefbe594fbe553fbef91fbe490fbefbefbefbefbefbefbefbe3cc37e3befbe2c6243285201fbef82f841c0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m4_spec : m4.Recognizes (fun v => (((2 * v 3 = v 2 + v 1 + v 0) ∧ (wordTB.get (v 2) = 1)) ∧ (wordTB.get (v 1) = 1))) :=
  (m2_spec.inter (m3_spec.reindex (m := 4) (@Fin.cases 0 (fun _ => Fin 4) 1 (Fin.elim0)))).transfer m4
    (tripleCover 4 126 ⟨5, 0x23384a728c2339c2528c2339c2528b1eb4b90d53dcc6ac67088c029d8f7ae095208619422202944b9cc435ab4a94863deb4b9cc435ab19ce1118c3014a119ce14a94811080a504630c0528682a1080⟩ ⟨3, 0x2492db5b4da48904812492496db6492495b4c5b65b6db656d26d24d22412402406d36d26d22410404d2689009000240⟩ ⟨6, 0xf7ef3bfbefbefbefbefbefbecf0fb2bf1bbefbefbefbefbefbefbeeb7fb9db8d7eb2b5dfb7efbed3efbefbefbefbeaa6a23a659e18a4fa0fbe5fefbe594fbe553fbef9ffbefbe79c75b3cc34e47e490f99698fbe2c6243285201f82f841c0⟩ ⟨7, 0x810078fbd0078f810078fbb728d0810078f810078f810078fbd0078f810078f8131fbe810078f810078f810078fbb728d0810078f8131fbe810204081020408102040bd020408102040bb72e5e8102040813265d8102040bd020408102040bb72e5e8102040813265d810204081020408304183cb041838304183c5999b2830418383041838304183cb04183060e040060e040060e040640e0408304183838d7ae830418383041838304183c5999b28304183838d7ae060e0405ccee5e060e04006be65d060e040640e040060e0405ccee5e060e04006be65d060e040060e0401e3c70ea03c70e1e3c70e7d45e4f1e3c70e1e3c70e1e3c70ea03c70e060c285060c285060c285640c2851e3c70e1efdbbd1e3c70e1e3c70e1e3c70e7d45e4f1e3c70e1efdbbd060c2855ccd631060c28506bcbad060c285640c285060c2855ccd631efe7a0fa50078fede38f5911d3a6810078f810078fefe7a0fa50078f810078f810078f8f4930f810078f81007f281111a2810078f810078fede38f5911d3a681007f281111a28921127810078f81007a3810078f8f4930f810078f8921127810078f81007a3810078f810078f810078f81020408102040efe7cc0a502040ede3c77911e3d281020768112248efe7cc0a502040ede3c77911e3d28f4a940810204089224478102040810204081020408f4a9408102040b97a80fb50078f9975f51956dd4e810078f810078fb97a80fb50078f810078f810078f8f4930f8b0078f81007bf812db3b810078f810078f9975f51956dd4e81007bf812db3b89211278518f2481007a3810c91f8f4930f8b0078f89211278518f2481020408102040b97af40b502040fbf3603b104183f7eb4edab64d9a83041838304183fbf3603b104183060e040060e040dbb3cc0340e04083041838304183b360d038304183060c28506bcbad060c285060c28581020768112248810204081020408102044810204081020408102040892244781020408102044810204081007a3810c91f810078f810078f9976edc956edda810204c812e5cab97af40b5020409976edc956edda8f4a9408b020408922447851a345810204081020408f4a9408b02040810204c812e5ca810204081020408102044810e1c2810204081020408922447851a3458102044810e1c2810078f810078f810078f810078f810204081020408102040810204083041ea835868c83041838304183f7eb4edab64d9a83041ea835868cd5a7c77186e3d2060e0760636248dbb3cc0340e040d5a7c77186e3d2ad5461b8304183830418d8304183b360d038304183ad5461b8304183366a940060e0401a32447060e040060e040060e040366a940060e040060e0760636248060e040060e040830418d830418383041838304183060e044060e040060e040060e0401a32447060e040060e044060e040ebd398e4c3c70ee5c786f449d0251e3c70e1e3c70eebd398e4c3c70e060c285060c285dbb3585340c2851e3c70e1e3c70e4e9928e1e3c70e1e3c76e1e8c9a11e3c70e1e3c70ee5c786f449d0251e3c76e1e8c9a1d5a7467186c519060c2cd063420bdbb3585340c285d5a7467186c51946890a01e3c70e1e3c7131e3c70e4e9928e1e3c70e46890a01e3c70e3668c85060c2851a3058a060c285060c285060c2853668c85060c285cd95903c904183c789733c38153083041838304183cd95903c904183060e040060e04066caf40600e04083041838304183b360d03af0418383041af837cb2b83041838304183c789733c38153083041af837cb2b5ebaedc56aadda060e04c065a5ca66caf40600e0405ebaedc56aaddaad5461ba94c418830418d8324109b360d03af04183ad5461ba94c418366a940300e0401a324471222345060e040060e040366a940300e040a34278e9c3c70e7ef9ebc76e9cb81e3c70e1e3c70ea34278e9c3c70e060c285060c28566c9885600c2851e3c70e1e3c70e4e9928e483c70e060c2cd063420b060c285060c2851e3c7131e3c70e1e3c70e1e3c70e060c284060c285060c285060c2851a3058a060c285060c284060c285060e04c065a5ca060e040060e040830418d832410983041838304183060e044060a1c2060e040060e0401a324471222345060e044060a1c28304183830418383041838304183060e040060e040060e040060e0401e3c7371ed9ab41e3c70e1e3c70e7ef9ebc76e9cb81e3c7371ed9ab45eb96ac56a94a8060c2970658a9466c9885600c2855eb96ac56a94a846890a03e78e9c1e3c7131e488904e9928e483c70e46890a03e78e9c3668c85300c2851a3058a1220386060c285060c2853668c85300c285060c285060c285060c285060c285060c2970658a94060c285060c2851e3c70e1e3c70e1e3c70e1e3c70e1e3c7131e488901e3c70e1e3c70e060c2840608080060c285060c2851a3058a1220386060c2840608080⟩) (by decide +kernel)

-- (z): (TB[z]=@1)
def m5 := table 1 0x5 ⟨3, 0xb6b84d688⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m5_spec : m5.Recognizes (fun v => (wordTB.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordTB_padded 0 1).transfer m5
    (pairCover 1 6 ⟨3, 0x25688⟩ ⟨3, 0x25688⟩ ⟨3, 0x8e4a4c688⟩) (by decide +kernel)

-- (z, y, x, n): ((((2*n=x+y+z) & (TB[x]=@1)) & (TB[y]=@1)) & (TB[z]=@1))
def m6 := table 4 0x2040881110001 ⟨8, 0x9393939393939393939393939393939361479393939393939393939393939393614793936050939393939393934d939361475f459393939393939341939393939393939393939393624893939393939361475f4560505e9393939341934d5d5c72939393939393936f5a680f939393939393930b9393939393939393939393935293479393939393939393939393939372939393939393936f5a680f6e6b6d0e9393930b936a6c0a939393939393939352934793519350939393939393934d93524f474393939393939393409393939393939393939393935393489393939393524f4743514e509393939340934c4d4b7673744a755362489393934993526147719393939393939369599393680f939370939393939393935b9359935a930f9393939393930b939393939393939393939393939393930b93939393939393939349939393479393939393939393939393719393939393939369596764680f660d93939363930b650993939393939393934993469347934593939393939393419370939393939393935b5859555a570f0c9393935493560b0693939393939393934944939347439393939393939340939393939393939393934a9393934893939349444642474345939393933f9340413e939393939393938493939393939393939393933d939393349393933c9393933b93939393933d933393939393933c933a9393939393933d329393939393933c3893939393939393939393933d93939334939393939393939393939393933d933393939393939393939393939393933d329393933c9393933b939393939393939393939393939393349393939393939330939393939393939393939393938a938f9393939393899391939393939393939393939393939393939393939393938a869393939393938988939393939393939393939393933c933a939393939393939393849383938d938f93939381938c93929393939393939333939393939393932993939393939393939393937e9393938f9393937d93939390939393939393939393939393939393939393939393937e789393939393937d7c9393939393939393939393939393939393849383938d938f93939381938c9392939393939393939393939393938a938f93939393938993919393937e9393938f9393937d939393909393939393939393939393939393938f939393939393938e93939393939393939393939393932221939393939393201f9393939393933c3893939393939393939393848293938d869393938093938c8b9393939384828378939393939380817f9393939393939332939393939393931e93939393939393939393937b939393869393937a939393879393939393939393939393939393939393939393937b937893939393937a9379939393939393939393939393939393939393848293938d869393938093938c8b93939393939393939393939393938a869393939393938988939393933493939393939393302d2f2b9393937b939393869393937a939393879393939393939393939393939393938693939393932c2e2a9393939393939393939393939393938593939393939393939393939393179316939393939315931493939393939393939393939384828378939393939380817f939393939393939393939393939393933d323393349393933c383a363b37393593939393939393319393939393937e789393939393937d7c9393339393939393939329269393282493939393937b937893939393937a93799332939393939393931e931b931d931993939393939393939393939393939378939393259393272393939393939393939393931a931c93189393939393939393939393939393937793939393939393939393931393939312939393119393931093939393939393937673744a75536248939393499352614793939393939393936f5a680f939393939393930b9393939369599393680f939393939393930b9393624893939393939361479393939393935b9359935a930f939393939393930b93539348939393939352934793939393934a93939348939393499393934793939393939393939393930f939393939393939393939393939393729393939393939393939393939393937193939393939393939393939393939370939393939393930b9393939393939393939393939393936f5a680f6e6b6d0e9393930b936a6c0a6248939393939393614793936050939393939393934d93939393939393939393539348939393939352934793519350939393939393934d93939393939393939393939393939393930f9393930e9393930b9393930a939393939393939393939369596764680f660d93939363930b6509624893939393939361475f4593939393939393419393939393939393939393934a9393934893939349934693479345939393939393934193939393939393939393939393939393930f930d93939393930b930993939393939393939393939393624893939393939361475f4560505e9393939393939393930f930d930e93939393939341934d5d5c93939393939393930b9309930a93089393939393939307935b5859555a570f0c9393935493560b065393489393939393524f474393939393939393409393939393939393939393934a9393934893939349449393474393939393939393409393939393939393939393939393939393930f0c9393939393930b0693939393939393939393939393935393489393939393524f4743514e509393939393939393930f0c93930e93939393939340934c4d4b93939393939393930b0693930a05939393939393930493934a93939348939393494446424743459393939393939393930f0c0d93939393939393933f9340413e93939393939393930b0609039393939393939302939393933d323393349393933c383a363b3739359393939393939393939393933493939393939393939393939393339393939393939393939393939393329393939393939393939393939331939393939393939393939393302d2f2b93939393932c2e2a9393292693932824939393259393272393939393939393939393939393932221939393939393201f9393939393939393931e931b931d93199393931a931c93189393939393939393939393939317931693939393931593149393939393939393939393939393939393939313939393129393931193939310939393939393939393939393939393930f0c0d930e9393930b0609030a0508019393930293040700⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m6_spec : m6.Recognizes (fun v => ((((2 * v 3 = v 2 + v 1 + v 0) ∧ (wordTB.get (v 2) = 1)) ∧ (wordTB.get (v 1) = 1)) ∧ (wordTB.get (v 0) = 1))) :=
  (m4_spec.inter (m5_spec.reindex (m := 4) (@Fin.cases 0 (fun _ => Fin 4) 0 (Fin.elim0)))).transfer m6
    (tripleCover 4 343 ⟨6, 0x23894468a17597ae6964719b2aa6caa97de7fbf7cbadc75d38ae68e586292051345071b65806cf70dfceefdbbcfacb9f70dfceefcf6ebdcf0eb7316780aa8a675d655f79d49a207cb9f3bcfacb9cafc6e0ed0b0bee36d273c32bf1b8336d089cf0cafc6e379d86e35174137d8fd4e2f42badcce7618fe3514e2f410aeb7e763f8d4eb2baa6a23a659e1ad77e29209a39618a48165154d149051379c75b65a61c6cf30d38b1890ca14804cb2baa6a23a659e1b2b5dfb492f42914196021070060c5042100fbe8a482a9a88e996786292059455345241759455379c75b65a61f79c75b3cc34e2c62432852013cc34e4524196980841c0fbe2c6243285201f82f841c0⟩ ⟨3, 0x1248824249244900120ed6eb75b6db6db6db6dd924325b6d6db4d34618600edb6db6db6d488000861865b6dad34d349a208204321865b6db6b4da69a692688201021861861b2126db6db0c261b6184c36c32430c30d69a69a6886c0005b6930db6db6549104104001a69344821a69344821a6da69a68824100849a688208200208⟩ ⟨8, 0x939393937f79787c7893939393939382808b7b7a878688869393939393939393939384838d8f818c927e8f7d908a8f89918f9393939376737475939393939393939393939393939370719372939377858e939393939393939393939393939393935b58555754566959676466636593939393939393939393939393939393934a9349444642936f5a686e6b6d6a6c93939393939393939393939393939393939393939393935393524f43514e9393939393939393939393939393939393939393939393939393939393939393939393939393939393936248939361475f4560505e93933d323c383a363b373935933233343f3e404c4b93939393414d5d5c939393939393939393939331931e931b931d93191a1c18292628242527239393139312302d2f2b2c2e2a93931793169393939393939393939322210f0c0d0e1193101593149393201f93930b0609030a050801930293040700⟩ ⟨9, 0x8dc58a00f3a03ca00f8cc48a00f2c0a4a00f2803ca00f28094a00f2803ca00f2803ca00f8dc58a00f3a03ca00f8cc4a733b2c0a4ae272803ca13a28094a8232803ca00f2803ca00f6ab9c06503db18065001940065001b0c06506ab5006053dab406050181406050198c06050194006500194006506bba006503f94006506ab9da6e63db18f2e50194006e401b0cb8e30181406050181406056bb5806053f81406052803ca00f2803ca00f9e83dd00f6403ca00f9e4f9cee263b018cbe2803ca0e0282f586bb8d454e80f2803ca00f8c440b0292803ca00f2803ca0252803ca00f2803ca00f2803ca00f8d454e80f2803ca00f8c440b0299b4e0ac262803ca025284dca6212803ca00f2803ca00f8714218508514006507ac71dd1b67c683a7401940071901c601a5801940065001940065057b1cf6c60194006500194006c30194006508701618058501406057abd1dcf367bc83a1c0181406f101bc01a0c01814060501814060557ab8f6ad01814060501814066301814060501940065001940065058b20fe5001940065057b1cf6c656314eec40194006c301b08b6c101814060501814060558ac0fe050181406052880ca2032880d52a82880ca2032880d4ea628140a05028140a05028140a05028142489f28140a050281420a9928140a05028140a0502880ca2032880ca2032880ca2032880ea83a2880ca2032880ea6392880ca2032880ca20328140a05028141170128140a05028140c1002880ca2032880ca2032880ca2032880e922e2880ca2032880e902d2880ca2032880ca20328140a0502814104fe28140a05028140bcfd2880ca2032880ca2039180e44039080ca2039047e3cd78eac5007f2880ca2d528abcf87b86c30a2038480ca20377bb8a20367074a20385c2a12032880ca2036833d9c1d2880ca2032880ca2032880ca203401fca2032880ca2032880ca20328834a2032880ca2032880ca2032880ca20d2880ca2032880ca2032880ca2033e1eca2032880ca2032880ca2032880ca20386c30a2038480ca20377bb9daec67075d61b2880ca2032880ca203401fcfc032880ca2032880ca2ea28835d20b2880ca2032880ca2033e1ecf4792880ca2032880ca25c2880ca20385c2a12032880ca2036833d9c1d66b31961a2880ca2032880ca203401fca2033e80ca2032880ca20d28b2992092880ca2032880ca2033e1eca2033c1dca2032880ca2032896ca2032880ca2032880ca203401fcfc033e80ca2039e941d05064140a0509e471cf1b63c698c742803ca00f2803ca00f2803ca00f2803e49352803ca00f2803ca00f2803ca00f4f83ca00f2803ca00f2803ca00f2803d3e0f2803ca00f2803ca00f2803e0b342803ca00f2803ca00f078381e0e07838e672078381e0e07838e2702803ca00f4c9cd30672803ca00f281c52a6f2803d32732803d2e662803ca0712803d286d28140a05028142489f28140a050281420a9928140a0504f940a05028140a0504cc913101281413e5028140a050281413324281412efe28140a050284152b0428140a05028140a05028140a10528141290328140a05028140a0502880ca2032880ca2032880ca2032880d52a82880ca2032880ca2032880ca203a680ca2032880ca2032880ca2032880e9a032880ca2032880ca2032880d4ea62880ca2032880ca20301940065001940d29f0194006500194098992880ca203a61a6ac3a2880ca20328932aa4a0194006505414006500194006505349149012880e98692880e962e2880ca24c2880e9448019415050019400650019414d240194144fe078381e0e078381e0e078381e0e07838e6722803ca00f4f83ca00f2803ca00f4c9cd3067078381e0e078381e0e078381e0e9a8381e0e2803d3e0f2803ca00f2803d32732803d2e66078381e0e078381e0e0783a6a0e078381e0e2803ca00f2803ca00f924d6020f7f03ca00f6ab51a6d23dab4f2d10181406650198cb86457ab8f6ad562aceeaa01814066301988b6613e1ecf4793c1dcec752880ca25c2896cb45928140a11928461865828140a05028140a0508cb9ca0502c318a05028140a0502830ca0508c31cb0c628140a05028140a0c328140a050631d0a05028140a05061960a05028140a05028140a05028140a0508dba0a0503a140a0508cb9e72e62c318aee528140a0e42830ca8e3631d1ca5028140a05061961c65728140a05028140a05028140a0508d320e85028140a0508c31cb0c69b314acc428140a0c328308a6c1631d0a05062140a05061960a05060958a05028140a05428140a05028140a05028140a05028140a0502814ca05028140a05028140a050631d1ca5062140a05061961c65760959f25528140a0542814df05228140a05028140a05001940065001c153904019400650019400650019400705019413703019400650019400650078381e0e07838e270078381e0e078381e0e01814060501814d26801814060501814984b01814060554014060501814060553511494e018155005018140605018154d4401815453f01814060501d0d39510181406050181406050181407430181537420181406050181406052803ca00f281c52a6f2803ca00f2803ca00f078381e0e9a51e6750078381e0e07d1a61522803ca00f2803d16672803ca00f2803cc041078381e0e078381e0e078381e0e0783a5b502803e020f2803ca00f2803e012d2803dff2c078381e0e0783a574f078381e0e078381e0e2803ca12b2803df72a2803ca00f2803ca00f28140a05028140a05028140a0504f940a05028140a0504cc91310128140a050284152b0428140a05028140a05028140a05028141170128140a05028140a05028142025028140a05028140a05028140c10028140a05028140a05028142008b28141fe8a28140a06028141f65f2880ca203a680ca2032880ca203a61a6ac3a0194006500194006500194006505414006502880ca20328932aa4a2880ca2032880ca20301940065053491490101940065001c1539042880ca2032880ea83a2880ca2032880ea6390194006500194006500194006500194123012880d3c032880ca2032880d24912880d208f019400650019400650019407450019400650019400650019411d000194006500194006502880ca28e2880d1a8c2880ca2032880ca20301940728b019406e8a01940066001940305f078381e0e9a8381e0e078381e0e9a51e6750018140605018140605018140605540140605078381e0e07d1a6152078381e0e078381e0e01814060553511494e01814060501d0d3951078381e0e0783a5b50078381e0e0783a574f01814060501814060501814060501815234e0181406050181406050181474050181406052803ca0712803d286d2803ca00f2803ca00f0783a69470783a6541078381f460783a5f4582cd2093381cca05312803ca130284bca12e2803ca00f2803d04662803ca00f2803cbc35078381e0e078381e0e078381e0e0783a53412803ca00f7f03ca00f2803ca00f7eca5f928078381e0e0783a4f40078381e0e078381e0e2803ca00f2849df5262803ca00f2803ca00f28140a05028140a050281413e5028140a050281413324281412efe28140a1052814129039227e02507f140a05082a66089881a5e049628140a05028140a05028140a0502814104fe28140a05028140a05028140a0507f140a05028140a09528250a09328140a05028140a05028140a05028140bcfd28140a05028140a05028140a0507ea09f88128140a05028179f45d2880e9a032880ca2032880e98692880e962e0194006500194006500194150500194006502880ca2032880ca20354aa13c034e80ca2032880ca24c2880e94482880ca2032880ca203019414d240194144fe01940070501941370353a994aa451a8942a02880ca29c28a6ca29a34a7c74501714006502626494982425c8c962880ca2032880e922e2880ca2032880e902d0194006500194006500194006500194110fe2880ca2034e80ca2032880ca20344a210e8601940065001940065001940065017140065001940069501a500693019400650019400650019400650019410afd0194006500194006502880ca20328a1508832880ca2032880ca20301940065016a085681019400650019782a5d0783a6a0e078381e0e0783a69470783a6541018140605018140605018155005018140605078381f460783a5f45078381e0e078381e0e018154d4401815453f018140743018153742349a074051701406052612c94492411c8c45078381e0e0783a5341078381e0e0783a4f4001814060501814060501814060501815113f0181406050181406050181406051701406059e83dd00f6403ca00f9e4f9cee263b018cbe078381e0e078381e0e8b83a2c0e8a8381e0e2803ca0e0282f586bb2803ca00f2803ca00f8a44e25118843c5228078381ef707bd84a248cc48a00f2c0a4a00f2803ca00f28094a00f713841e0e5f0381e0e7037c1e0e5dae81e0e8c440b0292803ca00f2803ca0252803ca00f602fd7c0e078381e0e5eaf176ba078381e0e632f8a00f2803ca00f61aeca00f2803ca00f078381e0e078381e0e148a01e0e078381e0e28140a05028140a0509e941d05064140a0502803ca00f2803ca00f8dc58a00f3a03ca00f2803ca00f2803ca00f8d454e80f2803ca00f078381e0e07ad41e0e078381e0e078381e0e078381eb5078381e0e078381e0e078381e0e128901e0e078381e0e078381e0e078381e0e9e471cf1b63c698c7428140a1192846186588dba0a0503a140a0508cb9ca0502c318a0508d320e85028140a0508c31cb0c628140a05028140a05028140a050631d0a05028140a05028140a0502830ca05028140a05028140a05028140a0c328140a05028140a05028140a05061960a05028140a05028140a05028140a0508cc4a733b2c0a4ae272803ca13a28094a823713841e0e5f0381e0e7037dbcdd5dae9b8db632f9ca0f2803ca00f61aedc6dc2803ca00f078381e0e078381e0e148a04e0e078381e0e078381eda07ad5b2d8078381e0e078381e0e2803ca0d92803ca00f2803ca00f2803ca00f128904622078381e0e078381e13078381e0e8dba0a0503a140a0508cb9e72e62c318aee528140a05028140a050631d1ca5028140a0508c440b0299b4e0ac262803ca025284dca621602fd7c0e078381e0e5eaf176ba5cae16eb6632f8a00f6203ca00f61aeca00f60adca00f078381e0e078381e0e148a01e0e130381e0e078381eb507ad166b2078381e0e078381e0e2803ca00f282cca00f2803ca00f2803ca00f128901e0e108801e0e078381e0e078481e0e8d320e85028140a0508c31cb0c69b314acc428140a05028140a050631d0a05062140a050924d6020f7f03ca00f82cd2093381cca0531078381e0e078381e0e399c8ce0e330381e0e2803ca00f2803ca00f2803e020f2803ca00f2803ca00f2803ca00f2803ca00f7f03ca00f2803ca130284bca12e2803ca00f2803ca00f389c0de6e369b0d66a078381e4f079381e4d2803e012d2803dff2c2803ca12b2803df72a07838ce0e078381e0e078388240078387e3e2803ca00f7eca5f9282803ca00f2849df526078381e0e330381e0e078381e0e1a8d06632632f9ca0f6203ca00f61aedc6dc60addf325078381e0e078381e0e148a04e0e130381e0e28140a05028140a0509227e02507f140a0509180e44039080ca2039047e3cd78eac5007f0194006500194006508714218508514006502880ca2d528abcf87b2880ca2032880ca2037ac71dd1b67c683a7401940071901c601a5877bb8a20367074a2032880ca20328834a2036bba006503f94006506ab9c06503db1806506833d9c1d2880ca2032880ca20d2880ca20358b20fe5001940065057b1cf6c6019400650401fca2032880ca2033e1eca2032880ca2030194006500194006500e9d006500194006508b83a2c0e8a8381e0e8a44e25118843c52280181406050181406058701618058501406052880ca2032880ca20386c30a2038480ca2032880ca2032880ca20385c2a12032880ca203018140605018151d08018140605018140605018147238018146e360181406190181430170181406440190c0642018140605018140605018140605018150b07018140605018140605018140605168b0562a018140605018582a1428140a0e42830ca8e328140a05028140a05061961c65728140a05028140a05428140a05028140a0c328308a6c128140a05028140a05061960a05060958a05028140a0502814ca050078381e3d07838783b078381e0e078381e0e078381e0e078c4602f078381e0e078381e0e2803ca0d9282cdf1062803ca00f2803ca00f128904622108803e1e078381e1307848221082a66089881a5e049628140a09528250a09328142025028140a05028142008b28141fe8a28140a0507f140a05028140a0507ea09f88128140a05028140a050631d1ca5062140a05028140a06028141f65f28140a05028140a05028140a05028179f45d28140a05028140a05061961c65760959f25528140a0542814df0522803ca00f2803ca00f2803ca00f2803ca00f28140a05028140a05028140a05028140a05001940065001b0c06500194006500194006500194006c3019400650019400650019400650069600650019400650019400650019400650078381ef707bd84a24078381e0e078381e0e7abd1dcf367bc83a1c0181406f101bc01a0c7037c1e0e5dae81e0e078381e0e07ad41e0e6bb5806053f81406056ab5006053dab406055eaf176ba078381e0e078381eb5078381e0e58ac0fe0501814060557ab8f6ad018140605148a01e0e078381e0e128901e0e078381e0e0181406050181406050e87006050181406050181406050198c060501814060501814060501814066301814060501814060501814060506830060501814060501814060501814060577bb9daec67075d61b2880ca2ea28835d20b6bba006503f94006506ab9da6e63db18f2e5401fcfc032880ca2033e1ecf4792880ca2030194006500194006500e9d036500194006500194006e401b0cb8e30194006500194006502880ca25c2880ca2032880ca2032880ca203069601657019400650019400654019400650078381e0e078381e0e713841e0e5f0381e0e7037dbcdd5dae9b8db078381eda07ad5b2d86bb5806053f81406056ab51a6d23dab4f2d1148a04e0e078381e0e128904622078381e0e0181406050181406050e87036050181406056833d9c1d66b31961a2880ca20d28b29920958b20fe5001940065057b1cf6c656314eec4401fca2033e80ca2033e1eca2033c1dca2030194006500194006500e9d006500d14006500194006c301b08b6c10194006500194006502880ca2032896ca2032880ca2032880ca2030696006500495806500194006500194c0650078381e0e078381e0e602fd7c0e078381e0e5eaf176ba5cae16eb6078381eb507ad166b258ac0fe0501814060557ab8f6ad562aceeaa148a01e0e130381e0e128901e0e108801e0e0181406050181406050e87006050d014060554aa13c034e80ca20353a994aa451a8942a001940065001940065034a7c74501714006502880ca2032880ca2032880d3c032880ca2032880ca2032880ca2032880ca2034e80ca2032880ca29c28a6ca29a2880ca2032880ca2032626494982425c8c9601940069501a5006932880d24912880d208f2880ca28e2880d1a8c01940745001940065001940728b019406e8a2880ca20344a210e862880ca20328a15088301940065017140065001940065016a085681401fcfc033e80ca2033e1ecf4793c1dcec750194006500194006500e9d036500d1400650399c8ce0e330381e0e389c0de6e369b0d66a018140605018140605349a07405170140605078381e0e078381e0e07838ce0e078381e0e078381e0e078381e0e078381e0e330381e0e0181406650198cb864018140605018140605078381e13078381e0e078381e0e078381e0e06830160a01814060501814060401814060501814066301988b661018140605018140605078381e0e078481e0e078381e0e078381e0e06830060504820060501814060501808060501940066001940305f019400650019400650019400650019782a5d0194006500194006502880ca25c2896cb4592880ca2032880ca203069601657049580e550194006540194c02522880ca2032880ca2032880ca2032880ca203019400650019400650019400650019400650078381e4f079381e4d078381e0e078381e0e2612c94492411c8c450181406440190c0642078388240078387e3e078381e3d07838783b018147405018140605018147238018146e36078381e0e1a8d06632078381e0e078c4602f018140605170140605018140605168b0562a148a04e0e130381e0e128904622108803e1e0181406050181406050e87036050d0140605018140605018140605018140605018140605018140619018143017018140605018140605078381e0e078381e0e078381e0e078381e0e018140605018582a14018140605018140605078381e13078482210078381e0e078381e0e06830160a048200e06018140604018080200⟩) (by
      unfold Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (y, x, n): (Ez ((((2*n=x+y+z) & (TB[x]=@1)) & (TB[y]=@1)) & (TB[z]=@1)))
def m7 := table 3 0x1260000000000000000040000000000203190818a28003 ⟨8, 0xbdbdbdbdbdbdbdbd5748bdbd79bdbdbd5748555379bdbd4fbdbdbd0eac7f80274abd48bd77bdbdbd4a46484477bdbd3ebdbdbdbdac7f802758a2bdbd5748bdbd4bbda2bd4abd48bd0ebdbdbd27bdbdbd58a2a7a65748555379bdbd4fa9a456540ebd0cbd27bdbdbd4ba1a2a04a46484477bdbd3ea547a4450e0abdbd27bdbdbd0e0a0c0827bdbd5fbdbdbd6ebdbdbd6abdbabdbcbd93bd9fbdbdbab9bdbd9391bd93bd9fbdbabdbcbd8fbd9dbdb7bd2fbdbdbdbbbdbdbd9cbdbdb363bdbdb2b1bdbd9391bdbdbab96e6c6d5e6ab5b667bdbd8f8ebdbdb72a6e6c6db46b686967bdbdbdb8bdbdbd8dbdb0bd60bdafbdaea9a4bdbd58a2bdbda848bdbd5849bdbd5748bdbdbdbdbdbda9a4565458a2a7a6a84855535849567a57485553bdbdbd4f79bdbdbd5849bdbd5748bdbd5241bdbd5140bdbdbd3cbdbd79bdbdbd58495654574855535241bd4f5140504ebd3c4d4c81aaab767e7b7c26817f80707e7b7c26a5bda4bd4bbda2bda3bd48bd4bbd49bdbdbdbd0ebdbdbdbd4abd48bdbdbdbdbda547a4454ba1a2a0a34648444b4749784a464844bdbdbd3e817f80277e7b7c2677bdbdbd4bbd49bd7dbdbd0e5d5a5c0dbd595b06bdbdbdbd4abd48bd43bd41bd42bd40bdbdbd3cbd77bdbdbd4b4749454a46484443bd413e423f403dbd3b3c3abdbdbd6ebdbdbd6bbdb7bd2fbd93bd9fbdbdb72abdbd9391bdbdbd6abdbdbdbdbdbdbdbdbdbdbd38bd92bd9ebd8fbd9dbdbd9290bdbd8f8ebdbd3230bdbd655ebdbdbdbdbdb7bd2fbd2dbd2bbd62bd5ebdbdbdbdbdbdb72a6ab5b6676e6c6db4bdbd655ebdbdb363bdbdb2b1bdbd6463bd62bd5ebdb0bd60bdafbdaebd61bd60bdbdbd29bdbdbdadbdbdbd396e6c6d5ebdbdbd23bdbdbd5eac7f802781aaab7679bdbdbda9a4bdbd77bdbdbda5bda4bd7e7b7c26817f80707e7b7c26bdbdbd0e58a2bdbda848bdbd4bbda2bda3bd48bd76bdbdbd26bdbdbd70bdbdbd26bdbdbd79bdbdbda9a4565458a2a7a6a848555376bd75bd26bd74bd77bdbdbda547a4454ba1a2a0a34648447673bdbd2672bdbdbdbdbd23bdbdbdbdbdbdbdbd27bdbdbdbdbdbd37bdbdbd21bd8abd99bd88bd98bd87bd97bdbdbdbdbdbd8a89bdbd8886bdbd8785bdbdbdbdbd93bd9fbd92bd9ebd8fbd9dbdbdbdbdbdbdbd2fbdbdbd9cbdbdbd9bbdbdbd9abdbdbdbdbdbd655ebdbd6463bdbd3331bdbdbdbdbd8abd99bd88bd98bd87bd97bdbdbd96bdbdbd95bdbd3230bdbdbdbdbdbd2fbdbdbd1a18bdbdbd94bdbdbdbdbdbd1917bdbd1615bdbd9391bdbd9290bdbd8f8ebdbdbdbd6e6c6d5e6b6869676a353666bdbdbd39bdbdbd2abdbdbd8dbdbdbd8cbdbdbd8bbdbdbdbdbd62bd5ebd61bd60bd2ebd2cbdbdbdbdbdbd8a89bdbd8886bdbd8785bdbdbdbd382a2fbd37353634211e201cbdbdbd84bdbdbd83bd2dbd2bbdbdbdbdbd2abdbdbd14bd12bd1d1f1bbdbdbdbdbdbdbd82bdbdbdbdbd13bd11bd10bd0f0ebdbdbdbdbdbdbdbdbdbdbd817f80277e7b7c267dbdbd0e5849bdbd5748bdbd4bbd49bd4abd48bd27bdbdbd26bdbdbd5849567a57485553bdbdbd4fbdbdbdbd70bd0cbd26bd25bd0ebd0cbdbdbdbdbdbdbdbdbd79bdbdbd4b4749784a464844bdbdbd3ebdbdbdbd700abdbd2624bdbd0e0abdbdbdbdbdbdbdbdbdbd77bdbdbd7673752226727471700a0c082624256fbdbdbdbd6e6c6d5e6b6869676a353666bdbd655ebdbd6463bd62bd5ebd61bd600e0a0c08bdbdbd5fbdbdbdbdbdbdbd5e5d5a5c0dbd595b065241bdbd5140bdbdbd3cbdbdbdbdbdbd43bd41bd42bd40bdbdbd3cbdbdbdbdbd0ebdbdbd0dbdbdbd06bdbdbdbdbdbdbd58495654574855535241bd4f5140504e27bdbdbd26bd25bd0ebd0cbd0dbd0bbdbd3c4d4cbdbdbdbd06bd05bdbdbd04bd4b4749454a46484443bd413e423f403d27bdbdbd2624bdbd0e0abdbd0d09bdbdbd3b3c3abdbdbdbd0603bdbdbd02bdbdbdbdbd39bdbdbdbd382a2fbd37353634bdbd3331bdbd3230bdbdbdbdbdbd2fbdbd2ebd2cbd2dbd2bbdbdbdbdbd2abdbdbdbdbd29bdbdbd2827bdbd2326242522211e201cbd1d1f1bbdbd1a18bdbd1917bdbd1615bdbdbdbdbd14bd12bd13bd11bd10bd0fbdbdbdbd0e0a0c080d090b0706030501bd020400⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m7_spec : m7.Recognizes (fun v => (∃ x_z : Nat, ((((2 * v 2 = v 1 + v 0 + x_z) ∧ (wordTB.get (v 1) = 1)) ∧ (wordTB.get (v 0) = 1)) ∧ (wordTB.get (x_z) = 1)))) :=
  m6_spec.project m7
    (pairCover 4 613 ⟨8, 0x817f7d7c3333808c8b89883d34349393939393818c3a363b37317d292689302d2527232c2e2a201f8f7e8f338a8f348f76734952744a75536959636509716764660d496f5a680f0b6a6c0a72680f6e6b6d0e48527172939393939393939393933d9393939393939393939393939393414d61475f456050414d5d5c62485f4560505e0d0e0b07660d6d0e62485e073a8378817f297e787d7c8378817f7e787d7c939393939393837893817f937893797e787d7c9393783c3b84828d86808c8b308a86898884828d86808c8b8a86898893939393939393939384828d869393808c8b937b9386937a93878a86898893938684838d3d323334818c923c383a363b373935317e7d9033292628248a899134302d2f2b8f3d3233343c3839353334939393939393939393937673744a75537049525b595a9393939393937093719372939393939393939393939393939393939393937793852527232c2e2a8e2221201f3129262824252723302d2f2b2c2e2a2221201f9393935b5859555a579354935669596764660d6365094a4946454193939393939393934a93934944464245936f5a680f6e6b6d0e0b6a6c0a5348524751504d93939393939393939393935393489393524f4743514e5093624861475f4560505e0f0d0e93939393939393939393933d323c383a363b3739359393329393933393349393939393939393933f413e939340934c4d4b414d5d5c0b090a08079331931e931b931d9319931a931c931829262824252723939393139312302d2f2b2c2e2a939393179316932221939393930f0c0d930e93939311931093159314939393201f930b0609030a05080193930293040700⟩ ⟨8, 0xb9b9b8b8b9b8babcbcbbbbbabcbbb9b8babcbbb5b6b5b5b6b6b4b0b0b0b3b3b3afaeaeb2b1b1adadb4afaeafb2b1b2adacacaaabaaaaababa5a5a1a0a0a5a1a1a0a0a3a9a9a4a4a2a7a6a6a9a2a2a7a7a6a6a2a8a3a8b5b6b4b0b3afaeb2b1adb7b7acaaaba5a1a0a3a9a4a2a7a6a8787a76767373757572747171767672727474717274706f78787a7a70706f5f91919190908d8d8d8c8c90908e8e8c8c8b8b91908d8e8c8b89898986868686858584848383848383939f93939f9f929e9e9c9c9c9b9b92929e9e8f9d9d9b9b9a9a939f929e9c8f9d9b9a8a8a99998a998898988888989887879797969695959695956e6c6d6e6e6c6d6869676b6b68686969676766626160626161606065646365646463635e6b6b68696a6a66666164787a767375727471706f81817f7f8080817b7c7e7b7c817f807e7b7c7d7d777779796e6c6d5f6b6869676a666261606564635e828294942e2c2c3331312929292828392e2e2c2c2d2b2b33333131323030282823235d5a5c5d5d5a5a5c5c59595b5b4b4b474745454644444b4a46443e4b47454a4644423f43433e42423f3f3d3d5858494956565454485553535849574855534f5849565457485553514050525241414f5151404050504e4e272726262424252522262425392e2c2d2b333132302928383837373535363634343837373536342a2a2f2f2723262425223a3b3b3a3a4c3c3c4d4d4c4c0a0c08080e0a0c0807011c21211e1e20201c1c1d1d1f1f1b1b141412121311111412131311111a1a18181917171a18191917170d07070e0a0c080d0d09090b0b0710100f0f161615150603050101000606030305050101bd020204040000⟩ ⟨10, 0x34cd3018062b4bd0180649d27018060180601806368d3018062d8ad0180649d2701806018060180634cd3348de2b4bd374dc49d270180601806330cc368d3364d22d8ad360d149d27018060180635ccc34cd3018062b4ad018064a12701806018060180634cd3348d22b4ad344d14a1270180601806330cc0180601806018061642780a024bd2f4b92e1bc6f2b8ae2b4bd0180601806495250180601806018062dcae2d8ad0180601806495250180601806018062b8ae2b4bd2b0bc2ecba49525018060180628ca32dcae2d8ad2d4ac2d0ab4952501806018062cca301806018060180609c278d2334e9394e137268992b8ae2b4ad0180601806499250180601806018062b8ae2b4ad2b0ac2acab49925018060180628ca334cd3018062b4ad0180649d2701806018060180634cd3348d22b4ad344d149d270180601806330cc01806018060180609c2780a024bd2f4b92e1bc6f2b8ae2b4ad0180601806495250180601806018062b8ae2b4ad2b0ac2acab49525018060180628ca3358d6018067e61d0180634cd3018062b4ad018062c8b27e61d01806018062b8ae2b4ad0180601806390e301806862170180634cd3018062b4bd0180636cd601806849f901806368d3018062d8ad01806314c48621701806018062b8ae2b4bd01806018062e4b2849f901806018062dcae2d8ad0180601806164270180601806018061bc6f018060180601806358d67fa2a7e61d8a62834cd3348d22b4ad344d1390e389a25862178922334cd3348de2b4bd374dc36cd67f9fe849f97f5fd368d3364d22d8ad360d12c8b27e61d7e21c86e1a2b8ae2b4ad2b0ac2acab314c48621785a15852132b8ae2b4bd2b0bc2ecba2e4b2849f97e1f87ddf72dcae2d8ad2d4ac2d0ab49d27018060180635ccc7fdff354d57e9fa350d409c270985d01806018061bc6f018060180601806164271602601806018061bc6f0180601806018064952501806018062cca37edfb7e9fa2c0b02bcaf09c27018060945c018061bc6f018060180601806164270180615c25018061bc6f01806018060180609c270985d0945c16c5a1bc6f018060180648521164271602615c25158241bc6f018060180675d2109c27018060180601806268990180601806018064a1270180601806330cc8b22b388e187e1e380df09c270982601806018062689901806018060180649d270180601806330cc89dff354d57e9fa350d449925018060180628ca38862087e1e304c02fcbe09c270180609425018062689901806018060180649525018060180628ca3865fb7e9fa2c0b02bcaf09c2709826094250902426899018060180648521018060180601806491740180601806018064711c0180601806018065c5700180601806018065314b01806018069525e99263018060180665595711c4018069525e018069765c0180665595018066519401806018069525995a600180601806655ae711d601806018069525495a5601806018066b1ab755d401806952590180694e5801806655ae01806651ad01806952540180694e53018066b1ab018066a9a90180601806655ae711d601806018069525495a5601806018066b1ab755d401806018069525e9926301806018060180698a61018060180601806709c20180682e4a018064615f0180682609018068220801806926480180656d5a01806826440180690e42018060180665595711c401806018069525995a600180601806018069565f018060180601806709d101806018060180695655018060180601806741cf0180682e0b0180646118018068263b018068223a0180682e0b0180646118018068e609018068220801806018066419c729c9018060180680e031c87201806655ae01806651ad01806952540180694e53018066b1ab018066a9a9018069525e018069765c4917448d7348972451514711c83a51836504756b5c5705bd235b922451145314b93e4e9364c591634912448d23489228324b4812047d1f4791e4751d01806018060180696e5a01806018060180664591018060180682a4745557018060180681e0781a06018060180691a4554d52018060180681e419023f0180665595018066519401806952590180694e584917448d73489728323c4812047d6d4796c4756b5c5705bd235b9228320c5a9695a167599655916301806018060180694a57018060180601806645a501806018060180694a52018060180601806691a3018060180682a0a45515018060180681e3881a37018060180682a0a4551501806018068da0781a064912448d23489228320c5414f5391f5351e4751d018066419c0180666d9a0180680e03018061c070018060180664190705c1018060180680e041c87301806641900180663d8f0180680e04018061c071358d6018067e5f90180634cd3018062b4ad018062c8b27e5f901806018062b8ae2b4ad018060180609c270180601806018061bc6f018060180601806358d67f9fe7e5f97f5fd34cd3348d22b4ad344d12c8b27e5f97e1f87ddf72b8ae2b4ad2b0ac2acab49d270180601806330cc7fdff354d57e9fa350d409c270982601806018061bc6f01806018060180649525018060180628ca37edfb7e9fa2c0b02bcaf09c270180609425018061bc6f01806018060180609c270982609425090241bc6f018060180648521018060180601806018068d2334e9394e137268990180601806018060180680a024bd2f4b92e1bc6f018060180601806491240180601806018064711c01806018069525495a56018060180665595711c401806952540180694e5301806655950180665194018060180665595711c401806018069525495a5601806018060180695655018060180601806709c20180682e0b018064611801806826090180682208018060180664190705c1018060180680e031c8720180665595018066519401806952540180694e534912448d2348922451144711c83a0e8360d4751d4912448d23489228320c4812047d1f4791e4751d01806018060180694a5201806018060180664591018060180682a0a45515018060180681e0781a0601806641900180663d8f0180680e03018061c0700180622cff018063f8fd018064691a0180645114018060180621cf83dcf6018060180645d17451144711c83a51836504756b4912448d23489228320c5314b93e4e9364c591634912448d23489228324b018064696101806451510180682e4a018064615f018065791a018064511401806926480180656d5a018060180645d5945151018060180682a474555701806018065591745114018060180691a4554d5201806826440180690e4201806465190180646118018060180681e419023f018060180645916455150180601806018062150901806018060180681605018060180601806421070180601806018068fa3d4711c83a0e8360d4751d4917448d73489728323c4711c83a0e8360d4751d5c5705bd235b9228320c018068263b018068223a0180646560018064615f018068e6090180682208018065755c0180656d5a018060180681e3881a370180601806459584555701806018068da0781a0601806018065555454d5201806018060180621485018060180601806816350180682609018068220801806521190180646118018060180681e0781a06018060180651d1645515018060180601806239044912448d2348922451140180601806018063ccf2018060180601806451140180622c8b018062288a018064696101806451510180622c8b018062288a018065791a0180645114018060180621c8721886018060180645d5945151018060180621c8721886018060180655917451140180601806018062388e4917448d7348972451510180601806018062388e5c5705bd235b922451140180601806018061b86e018060180601806451510180601806018063ccf2018060180601806018068b22b0180687e1e01806358d6018067e61d0180689dff018067e9fa01806390e30180686217018067fdff018067e9fa0180636cd601806849f9018067f1fc018062b4bd01806358d6018062c4b101806889fc018062d8ad01806358d6018062c4b1018068b22b388e187e1e380df358d67fa2a7e61d8a62889dff354d57e9fa350d4390e389a2586217892237fdff354d57e9fa350d436cd67f9fe849f97f5fd7f1fc348de2b4bd374dc358d6354d52c4b151946889fc364d22d8ad360d1358d6354d52c4b17d546841fc018062b4ad01806390e30180630cc2018067f1fc018062b4ad0180636cd6018062e0b10180634cd3018062b4bd0180601806018060180601806368d3018062d8ad0180601806018060180601806841fc348d22b4ad344d1390e3388e130cc2779dd7f1fc348d22b4ad344d136cd6354d52e0b15194634cd3348de2b4bd374dc018060180601806330cc368d3364d22d8ad360d101806018060180635ccc7fdff018067e9fa01806358d6018067e5f9018067f1fc018062b4ad01806358d6018062c4b1018067fdff354d57e9fa350d4358d67f9fe7e5f97f5fd34cd3018062b4ad01806018060180601806018067f1fc348d22b4ad344d1358d6354d52c4b15194634cd3348d22b4ad344d1018060180601806330cc4a127018060180601806390e30180630cc20180649d2701806018060180636cd6018062e0b10180649d27018060180601806358d6018062c4b10180634cd3018062b4bd01806334cd01806290a401806368d3018062d8ad01806334cd01806290a40180634cd3018062b4ad01806334cd01806290a40180634cd3018062b4ad01806338cd01806294a401806340d0018062a4a901806018060180618c630180632cca018062809f01806018060180618c62018064a127018060180601806390e3388e130cc2380df49d2701806018060180636cd6354d52e0b1350d434cd3348de2b4bd374dc334cd01806290a4330cc368d3364d22d8ad360d1334cd01806290a435ccc49d27018060180601806358d6354d52c4b1350d434cd3348d22b4ad344d1334cd01806290a4330cc34cd3348d22b4ad344d1338cd01806294a4330cc4c13080632802317cdf24b52d4b12c4ad2b1b46d8862087e1e01806018062c8b27e61d01806018064f13b8c22f8ba2d7a5e84b52d4b1354ad34260974d9308060180200511444cd2d4c92c4c52b2446d865fb7e9fa0180601806314c48621701806018067edfb7e9fa01806018062e4b2849f901806018064c1304bd2f4b92e7813e4b52d4b12c4ad2b1b46d7d9f62b4bd01806018062c8b22c4b10180601806845f62d8ad01806018062c8b22c4b101806018068862087e1e304c02fcbe2c8b27e61d7e21c86e1a865fb7e9fa2c0b02bcaf314c48621785a15852137edfb7e9fa2c0b02bcaf2e4b2849f97e1f87ddf77d9f62b4bd2b0bc2ecba2c8b22c4b12c0b051545845f62d8ad2d4ac2d0ab2c8b22c4b12c0b07d1454f13b4e9394e137769d94b52d4b1354ad34260974d9304bd2f4b92e4f93e4cd2d4c92c4c52b2446d83df62b4ad0180601806314c430cc201806018067d9f62b4ad01806018062e4b22e0b1018060180601806018060180616427018060180601806018062b8ae2b4bd0180601806018060180601806018062dcae2d8ad01806018060180601806018060180683df62b4ad2b0ac2acab314c430cc2304c0771db7d9f62b4ad2b0ac2acab2e4b22e0b12c0b0515452b8ae2b4bd2b0bc2ecba01806018060180628ca32dcae2d8ad2d4ac2d0ab0180601806018062cca34c1308060180200511444b52d4b12c4ad2b1b46d7edfb7e9fa01806018062c8b27e5f901806018064c1304bd2f4b92e4f93e4b52d4b12c4ad2b1b46d7d9f62b4ad01806018062c8b22c4b101806018067edfb7e9fa2c0b02bcaf2c8b27e5f97e1f87ddf701806018060180609c27018060180601806018062b8ae2b4ad0180601806018060180601806018067d9f62b4ad2b0ac2acab2c8b22c4b12c0b0515452b8ae2b4ad2b0ac2acab01806018060180628ca34f13b4e9394e137268994b52d4b1354ad34260974d9304bd2f4b92e1bc6f4cd2d4c92c4c52b2446d49925018060180601806314c430cc20180601806495250180601806018062e4b22e0b101806018064c1304bd2f4b92e1bc6f4b52d4b12c4ad2b1b46d495250180601806018062c8b22c4b101806018064a5290180601806164273c4f13c0f03bcef0a82a2b8ae2b4bd0180601806298a6290a401806018062dcae2d8ad0180601806298a6290a401806018064a529018060180609c273c4f13c0f03bcef0a82a4a929018060180609c273b8ed3b0eb3a8e908c222b8ae2b4ad0180601806298a6290a401806018062b8ae2b4ad018060180629ca6294a40180601806018063a0e8398e60501401806018060180601806018063a0e7398e50380d018060180601806018062a8aa2a4a901806018060180618c630180601806288a12809f01806018060180618c62018060180649925018060180601806314c430cc2304c02fcbe495250180601806018062e4b22e0b12c0b02bcaf2b8ae2b4bd2b0bc2ecba298a6290a40180628ca32dcae2d8ad2d4ac2d0ab298a6290a4018062cca3495250180601806018062c8b22c4b12c0b02bcaf2b8ae2b4ad2b0ac2acab298a6290a40180628ca32b8ae2b4ad2b0ac2acab29ca6294a40180628ca38d2334e9394e137268994c13080632802317cdf24a1270180601806018068b22b0180687e1e01806499250180601806018068862087e1e018060180680a024bd2f4b92e1bc6f4f13b8c22f8ba2d7a5e880a024bd2f4b92e1bc6f4d93080601802005114449d2701806018060180689dff018067e9fa0180649525018060180601806865fb7e9fa0180601806358d6018067e61d018067f1fc018062b4ad018062c8b27e61d01806018067d9f62b4ad01806018067cdf20180601806018061b46d0180601806018064b52d4b1354ad34260974c1304bd2f4b92e4f93e4cd2d4c92c4c52b2446d4c1304bd2f4b92e7813e390e30180686217018067f1fc018062b4bd0180636cd601806849f901806889fc018062d8ad01806314c48621701806018067d9f62b4bd01806018062e4b2849f90180601806845f62d8ad01806018067a5e801806018060180626097018060180601806511440180601806018062446d0180601806018067813e0180601806018061b46d0180601806018064a1270180601806018068b22b388e187e1e380df358d67fa2a7e61d8a6287f1fc348d22b4ad344d17cdf27c5f001806018061b46d505ed018060180649d2701806018060180689dff354d57e9fa350d4390e389a2586217892237f1fc348de2b4bd374dc36cd67f9fe849f97f5fd889fc364d22d8ad360d17a5e850d4301806018062609779de601806018065114450d4301806018062446d789410180601806499250180601806018068862087e1e304c02fcbe2c8b27e61d7e21c86e1a7d9f62b4ad2b0ac2acab7cdf2018067bdee018061b46d01806501ec0180649525018060180601806865fb7e9fa2c0b02bcaf314c48621785a15852137d9f62b4bd2b0bc2ecba2e4b2849f97e1f87ddf7845f62d8ad2d4ac2d0ab7a5e80180650942018062609701806795e401806511440180650942018062446d01806785400180601806018060180601806268990180601806018064b52d4b12c4ad2b1b46d4f13b4e9394e137769d94b52d4b12c4ad2b1b46d4d9304bd2f4b92e4f93e358d6018067e5f901806841fc018062b4ad018062c8b27e5f9018060180683df62b4ad01806018064b52d4b1354ad342609701806018060180609c274cd2d4c92c4c52b2446d01806018060180616427769d9018060180601806260970180601806018064f93e0180601806018062446d018060180601806358d67f9fe7e5f97f5fd841fc348d22b4ad344d12c8b27e5f97e1f87ddf783df62b4ad2b0ac2acab0180622c8b018062288a018064691a0180645114018060180621c8721886018060180645d17451144711c83a0e8360d4751d4912448d23489228320c018064691a01806451140180682e0b0180646118018060180645d1745114018060180682a0a455150180682609018068220801806465190180646118018060180681e0781a060180601806459164551501806018060180621485018060180601806816050180601806018062388e4912448d2348922451140180601806018061b86e0180601806018064511401806018060180649174018060180601806481200180601806018065c5700180601806018065a969018060180680e041c8730180601806655ae711d6018060180680e031c87201806018066b1ab755d40180680e04018061c07101806655ae01806651ad0180680e03018061c070018066b1ab018066a9a9018060180601806491240180601806018065414f018060180664da874dd2018060180664190705c10180664da80180669da601806641900180663d8f0180601806018065314b0180601806018060180601806018066819f731cb01806018066419c729c9018066819f018066799d018066419c0180666d9a0180601806018064912401806018060180648120018060180680e031c872018060180665595711c40180680e03018061c070018066559501806651940180601806018064711c01806018060180601806018060180664d9370dc3018060180664190705c10180664d93018066499201806641900180663d8f0180601806018060180601806018060180620c82018060180601806018060180601806018061e47901806018060180601806018060180680e041c87301806018060180601806018060180680e031c872018060180601806018060180680e04018061c071018060180601806018060180680e03018061c07080a024bd2f4b92e1bc6f4c13080601802005114449d270180601806018067fdff018067e9fa01806495250180601806018067edfb7e9fa01806018060180601806018061b86e018060180601806018064b52d4b12c4ad2b1b46d4c1304bd2f4b92e4f93e358d6018067e5f9018067f1fc018062b4ad018062c8b27e5f901806018067d9f62b4ad0180601806511440180601806018061b46d0180601806018064b52d4b12c4ad2b1b46d01806018060180609c274f93e0180601806018061b46d01806018060180649d270180601806018067fdff354d57e9fa350d4358d67f9fe7e5f97f5fd7f1fc348d22b4ad344d15114450d4301806018061b46d505410180601806495250180601806018067edfb7e9fa2c0b02bcaf2c8b27e5f97e1f87ddf77d9f62b4ad2b0ac2acab511440180650942018061b46d018065014001806018060180601806018061bc6f018060180601806340d033ccf2a4a9318c6018061a06818c631a46932cca324c82809f31cc6018061a06718c62198652a8aa2a4a92a0a826c9b0180618c631846119064288a12809f2789d2709b0180618c621846017c5e358d6354d52c4b17d54634cd3348d22b4ad344d14f93e0985d01806018061b46d1b06c01806018067813e1602601806018061b46d1b06c01806018062c8b22c4b12c0b07d1452b8ae2b4ad2b0ac2acab4f93e018060945c018061b46d018061ac6b018067813e0180615c25018061b46d018061ac6b018067cdf27c5f07bdee2486a1b46d505ed501ec7adea7a5e850d43509421a86a2609779de6795e478d3f5114450d43509421a86a2446d78941785404fd3f4f93e0985d0945c16c5a1b46d1b06c1ac6b4f53d7813e1602615c25158241b46d1b06c1ac6b77d3d1642701806018060180601806018060180601806390e3388e130cc2779dd34cd3348de2b4bd374dc36cd6354d52e0b151946368d3364d22d8ad360d1769d9098260180601806260972589501806018064f93e0982601806018062446d2406c018060180601806018060180635ccc0180601806018060180609c270985d0180601806018060180601806018061642716026018060180601806018060180601806314c430cc2304c0771db2b8ae2b4bd2b0bc2ecba2e4b22e0b12c0b0515452dcae2d8ad2d4ac2d0ab769d9018060942501806260970180625093018064f93e0180609425018062446d0180623c6b018060180601806018062cca30180601806018060180609c27018060945c0180601806018060180601806164270180615c250180601806018060180601806769d90982609425090242609725895250937613d4f93e0982609425090242446d2406c23c6b4f53d09c270985d0945c16c5a01806018060180648521164271602615c251582401806018060180675d210180601806018061e078018060180601806148520180601806621886f1bc018060180660d836e5b901806621880180661d870180660d83018066058101806018060180620480018060180601806148520180601806018061e0770180601806018061485101806018066318b6f9bd018060180660d866edba0180601806621886f1bc018060180660d826e5b8018066318b01806629890180660d86018066158401806621880180661d870180660d82018066058001806018065fd7f6ddb70180601806018060180601806018065fd7e6ddb601806018060180601806018065fd7f018065f57d01806018060180601806018065fd7e018065f57c018060180601806018060180601806655ae711d6018060180664d9370dc301806018066b1ab755d4018060180664da874dd20180601806018061c873018060180601806709d10180601806018061c872018060180601806741cf018060180601806018060180646961018064515101806018060180601806018065791a0180645114018060180601806739cd0180601806018066fdbf0180646560018064615f018062348d018062308c018065755c0180656d5a018062350f018064390d018060180665595711c401806018066819f731cb01806018066419c729c901806018060180601806018060180601806721c7018060180601806719c5018065211901806461180180640d0201806405000180622cff018063f8fd01806018060180601806018060180665595711c4018060180664d9370dc30180601806018061c872018060180601806709c201806018060180601806018064691a0180645114018060180664190705c101806018060180601806018060180601806701c00180601806018066fdbf01806465190180646118018062348d018062308c018060180660d836e5b901806018065fd7f6ddb70180601806018066c5b10180601806018066c1b00180601806018060180601806018066318b6f9bd018060180601806018060180601806621886f1bc0180622c8b018062288a01806018060180601806018060180660d866edba01806018065fd7f6ddb7018060180660d826e5b801806018065fd7e6ddb60180601806018066d5b40180601806018066cdb20180601806018066c5b10180601806018066c1af018061cc72018060180601806110430180610841018061c8720180601806018060f43d018060f03c01806655ae01806651ad0180664d930180664992018066b1ab018066a9a90180664da80180669da64917448d7348972451514812047d6d4796c4756b5c5705bd235b922451145a9695a16759965591630180601806018061c071018060180601806645a50180601806018061c070018060180601806691a301806018060180601806018060180645d594515101806018060180601806018060180655917451144711c1d8761d47546d620180601806018062388e018060180601806689a10180601806018066358d018060180645958455570180601806224892208801806018065555454d5201806018062250c42d0a01806655950180665194018066819f018066799d4912448d2348922451145414f5391f5351e4751d018066419c0180666d9a018060180601806018065314b1fc7e1f47c52949018060180601806239040180601806018066659801806018060180665d96018060180651d164551501806018063f0fb3e8f9018060180621cf83dcf601806018060180601806018066559501806651940180664d9301806649924912448d2348922451144812047d1f4791e4751d0180601806018061c0700180601806018066459101806018060180601806018060180645d174511401806641900180663d8f018060180601806018064711c1d8761d47546d1b0180601806018062388e0180601806018066398e0180601806018066358d01806018064591645515018060180622489220880180660d830180660581018065fd7f018065f57d1e0781d8761d4751d07414852140501384e1304c0180601806018065dd770180601806018065d97601806018060180601806018066318b01806629890180601806018060180601806621880180661d870180601806018060180620c821cc721c47001806018060180601806018061e4791c8721c07001806018060180621c8721886018060180601806018060180660d860180661584018065fd7f018065f57d0180660d820180660580018065fd7e018065f57c204801fc7e1f47c1ec7a14852140501384e130531e0771d8761d4751d074148511404f1384d1304b0180601806018065ed7a0180601806018065e5780180601806018065dd770180601806018065d97501806018061c4700180601806018060dc360d43401806018061c0700180601806018060c0300bc2f018060180601806018064917448d734897245151018060180601806018065c5705bd235b922451144812047d6d4796c4756b4711c1d8761d47546d1b5a9695a16759965591634711c1d8761d47546d62018064696101806451510180646560018064615f018065791a0180645114018065755c0180656d5a018060180645d5945151018060180645958455570180601806559174511401806018065555454d5201806018060180601806018060180601806451515414f5391f5351e4751d5314b1fc7e1f47c52949018064691a018064511401806521190180646118018060180645d1745114018060180651d164551509c2701806018060180601806018060180601806358d6354d52c4b15194634cd3348d22b4ad344d14f93e0982601806018061b46d1b06c0180601806018060180601806330cc0180601806018060180609c27098260180601806018060180601806018062c8b22c4b12c0b0515452b8ae2b4ad2b0ac2acab4f93e0180609425018061b46d018061ac6b0180601806018060180628ca30180601806018060180609c27018060942501806018060180601806018065114450d43509421a86a1b46d50541501404fd3f4f93e0982609425090241b46d1b06c1ac6b4f53d018060180601806018064f13b4e9394e13726899018060180601806018064d9304bd2f4b92e1bc6f4b52d4b1354ad34260974a529018060180609c274cd2d4c92c4c52b2446d4a529018060180616427390e30180630cc20180634cd3018062b4bd0180636cd6018062e0b101806368d3018062d8ad01806314c430cc201806018062b8ae2b4bd01806018062e4b22e0b101806018062dcae2d8ad018060180626899018060180601806260970180601806018061bc6f0180601806018062446d018060180601806018060180601806018064c1304bd2f4b92e1bc6f4b52d4b12c4ad2b1b46d4a529018060180609c274b52d4b12c4ad2b1b46d4a929018060180609c27358d6018062c4b10180634cd3018062b4ad018062c8b22c4b101806018062b8ae2b4ad01806018061bc6f0180601806018061b46d018060180601806018060180601806018064a1270180601806018060180601806018060180649d2701806018060180601806018060180601806499250180601806018060180601806018060180649525018060180601806018060180601806018064912448d23489224511409c27098260942509024018060180601806485214812047d1f4791e4751d4711c1d8761d47546d1b018064691a018064511401806465190180646118018060180645d1745114018060180645916455150180601806018060180601806018060180645114018060ec3b018060e439018060701c018060681a01806018060180644d130180601806018060180601806018060180644d1201806018060180601806018060ec40018060fc3e018060701c018060681a018060ec3a018060e438018060701b018060681901806018060b82e0b02c01806018060601805816018061284a12048118460180601806018060180601806128491204711845018060180601806018060180601806018064451101806018060180601806018060180601806445100180601806018060180601806018060b8330c8310180601806060180581601806018060b82d0b02b01806018060601705815018062350f018064390d0180622c8b018062288a01806018062250c42d0a018060180621c87218860180601806018062150901806018060180621084018060180601806421070180601806018064190501806018060180623904018060180601806018060180640d0201806405000180622cff018063f8fd01806018063f0fb3e8f9018060180621cf83dcf6018060180601806214850180601806018063d4f41bc6f01806018063ccf21b46d1b06c1ac6b1a86a09c270982609425090240a82a080200781e0741d164270180601806018060a82a0180601806018063c4f13c0f03bcef0a82a018063a0e8398e6050143b8ed3b0eb3a8e908c22018063a0e7398e50380d334cd01806290a401806340d0018062a4a901806338cd01806294a40180632cca018062809f01806298a6290a401806018062a8aa2a4a9018060180629ca6294a40180601806288a12809f018060180609c270180601806018060a82a01806018060180609c2701806018060180608c22018060180601806018060180618c630180601806018060180601806018060180618c6201806018060180601806018060180618c630180601806018060180601806018060180618c6201806018060180601806018060180605014018060180601806018060180601806018060380d01806018060180601806018060180601806390e3388e130cc2380df34cd3348de2b4bd374dc36cd6354d52e0b1350d4368d3364d22d8ad360d126899018060180601806260972589501806018061bc6f0180601806018062446d2406c0180601806334cd01806290a435ccc340d033ccf2a4a9318c609c270985d01806018060a82a080200180601806164271602601806018060a82a080200180601806358d6354d52c4b1350d434cd3348d22b4ad344d11bc6f0180601806018061b46d1b06c0180601806334cd01806290a4330cc340d033ccf2a4a9318c6338cd01806294a4330cc32cca324c82809f31cc609c270982601806018060a82a08020018060180609c2709826018060180608c22084200180601806314c430cc2304c02fcbe2b8ae2b4bd2b0bc2ecba2e4b22e0b12c0b02bcaf2dcae2d8ad2d4ac2d0ab26899018060180601806260970180625093018061bc6f0180601806018062446d0180623c6b01806298a6290a4018062cca32a8aa2a4a92a0a826c9b09c27018060945c018060a82a018060781e01806164270180615c25018060a82a018060781e018062c8b22c4b12c0b02bcaf2b8ae2b4ad2b0ac2acab1bc6f0180601806018061b46d018061ac6b01806298a6290a40180628ca32a8aa2a4a92a0a826c9b29ca6294a40180628ca3288a12809f2789d2709b09c270180609425018060a82a018060781e0180609c2701806094250180608c220180607c1e018061e4791c8721c070018061e0781d8761d4751d0742689901806018061b86e2609725895250932486a1bc6f01806018061b86e2446d2406c23c6b1a86a0180601806018062388e01806018060180601806018062348d018062308c0180622c8b018062288a01806018062248922088018060180621c8721886018060180601806214850180601806018062108420c821cc721c47001806204801fc7e1f47c1ec7a1e4791c8721c070018061e0771d8761d4751d07401806018060180601806018061cc72018060180601806018060180601806018061c87201806018060180601806018060180601806018061c470018060180601806018060180601806018061c070018061bc6f01806018061b86e1b46d1b06c1ac6b1a86a018061a06818c631a46901806018060180601806018061a06718c6219865018060180601806018060501404c130180601806018060140501806018060380d0300b0180601806018060140401806018060180618c631846119064018060180601806018060180618c621846017c5e0180601806018060180605014018060481201806018060180600c03018060380d018060280901806018060180600c020180614852140501384e1304c018061284a1204811846018060f43d018060f03c018060ec3b018060e43901806018060c0300bc2f01806018060b82e0b02c09c270985d0945c16c5a0a82a080200781e0741d164271602615c25158240a82a080200781e1541d0501404c130481215054018060140500c0303c0f14852140501384e13053018061284a1204811846148511404f1384d1304b0180612849120471184501806110430180610841018060ec40018060fc3e018060f43d018060f03c018060ec3a018060e43801806018060dc360d43401806018060b8330c83101806018060c0300bc2f01806018060b82d0b02b09c270982609425090240a82a080200781e0a42809c2709826094250902408c220842007c1e0741d0180601806018060180601806018060180601806018060701c018060681a01806018060180601806018060701b018060681901806018060180601806018060180606018058160180601806018060180601806018060601705815018060180601806018060501404c130481204410018060140500c0303c0f0380d0300b0280902007018060140400c0200400⟩)
    (lowerCover 3 190 ⟨8, 0xb9b8babcbbb5b6b4b0b3afaeb2b1adb7acaaaba5a1a0a3a9a4a2a7a6a891908d8e8c8b8986858483939f929e9c8f9d9b9a8a99889887979695787a767375727471706f817f807e7b7c7d77796e6c6d5f6b6869676a666261606564635e82945d5a5c595b4b47454a4644433e423f3d584956545748555352414f5140504e392e2c2d2b33313230292838373536342a2f2723262425223b3a3c4d4c211e201c1d1f1b141213111a1819170e0a0c080d090b07100f161506030501bd020400⟩ ⟨9, 0x69f49a1cfe733396c9e471d8bc4617057fbe5eef376b9dc2db69b3d92c55eadd5eab52a752e9345a1d067d3d9dce26b3297cae512792c863f1d8dc662d158a44a1f0c84c1607017ebe5ecf378bb9d8ea74b9dcae471b89bedd6db69acd26732d92c6623017abb5bad166b258abd5aab552a54ca4512853e9c4da6930964aa491e8d45a29108641a0902803f1f0f4793c1d4e270371acce6632184ba5b2c158a852289409c4c249188642208fc7c3d1d8e872381b0d46833188bc5a2a1409848211007838190b8582a12088401e0e0602810040200c0400⟩ ⟨8, 0x817f337d7c33803d8c8b34898834813a368c3b378f317d292689302d7e33258f27238a342c8f2e2a8f201f3d7673744a4975535271695967646366650d097149726f5a680f68480f0b6e6b6a6d6c0e0a725283783a83817f787e7829817f7e7d7c787d7c8378817f78797e787d7c7884823c8d863b8482808d8c8b868a8630808c8b8a898886898884828d86807b8c8b867a878a8689888666410d6d4d0e626148475f4560505f45410d60504d0e5e5d5c62480b5e07767370744a75535b59495a52707172843d3283338d34073d3c3832813a36338c3b37349239353c383935317e337d3329269028248a348934302d912f2b8f77855b5859555a57545669594a6764660d4963466545094a4149444642456f5a5368480f6e6b6d0e52470b6a516c500a53484d524f4743514e503129262528272423252723302d2c2f2e2b2a2c2e2a8e22212221201f3d323c38323a363b37393533346248201f61470f5f450d60500e5e3f413e404c4d4b1e1b1d31191a1c18292628242513272312302d2f2b2c172e2a160b41094d0a5d5c080f0c0d0e222107111015140b0609030a05201f080102040700⟩ ⟨8, 0x5603490373030303565549547303035203030313ad79782d4a490303720303034a494847720303445903a403560349034ea403034a490303130303032d03030359a9a4a8565549544ea4a3a24a49484773030352aa58a557131203032d03030372030344a6a54c4b130311032d030303131211102d03036e03030303ad79782d03030371030303690303bbbd030395a003bb03ba03950394030395a00303bbbd030303bc0303039e03b5036503b303b20303909d0303ae2f0395039403bb03ba71706f6169b8b76a71706fb66d6c6b6a030303b9030303910303b4620303b1b00390038f03ae032eaa03a5035903a403a703490359034d03aa58a55759a9a4a85603490303030303a755495459584d8456554954030303527303030359034d03560349035303450351034203030325037303030359584d5756554954530345527aacab827776752ba6a503034ea403037a79787c7776752ba14903034e4d0303a6a54c4b4ea4a3a203030313030303034a49030303030303a14948474e4d4c834a494847030303447a79782d7776752b720303034e4d0303740303135e5d5c0f4a49030346450303035b5a07030303034342030303250303720303034e4d4c4b4a49484746450344033c033b03670361030338370303646169b8b76a71706fb60367036103b50365030364610303b46203b303b2036603650303b1b00303636203030336030303af0303033f71706f610303032c03030361030303710303036d0303ae2f030395a003ae032e0395039403030369030303030303939f0303909d039303920390038f0303030303030334030303030303ae2f0303030303ae032ead79782d7aacab8273030303aa03a50372030303a6a503030303032c030303037776752b7a79787c5903a403a70349034ea40303a1490303820303032b0303037776752b030303137c0303032b03030373030303aa58a55759a9a4a8a7554954828103032b7f030372030303a6a54c4b4ea4a3a2a1494847820380032b037e03030303032d0303035150424f032725264342414003252423030303330303032203038c9a03038a99038c038b038a038903038898030303030388038703030303030395a00303939f0303032f0303039e03030303036703610303909d030303030303039c0303039b03660365033e033d0303030303038c9a033c033b0303030303038a99030388980303039703030396032f0303031b031a039503940393039271706f616d6c6b6a0303032e0303039103030303030364610390038f03030303693231680303033f0303038e0303038d0303636203033a3903030303038c038b03030303342f2e030303383703030303038a038903880387333231302221201f030303860303038503032e0303031716130303030303030359584d84565549547c1203032b2a0303030303520303030313120303030303034e4d4c834a4948477c0311032b03290303030344030303031303110303030303828180282b7f7e7d7c1211102b2a297b030303037a79782d7776752b7403031359034d03560349034e4d03034a4903032d0303032b030303030303037303030303030303720303030303030371706f61131211100303036e6d6c6b6a69323168036703610366036503036461030363620303030303030361030303600303030303190318030b030a031e1d1c030303030303035f0303030303031514030309085e5d5c0f035b5a0753034503510342034645030343420303130303030f03030303032503030303030325030303030303070303030303030359584d57565549542d0303032b2a0303530345525150424f131203030f0e03034e4d4c4b4a4948472d0303032b0329034645034443424140130311030f030d030303033f03030303033e033d033c033b03033a39030338370303033603030335342f2e033332313003030303032f03030303030303032e032d03032c2b2a292803272526030303030706030303020303032524230303030307030503030301032221201f031e1d1c031b031a031903180303171603031514131211100f0e0d0c0303030303030303030b030a0303030303030908030303030706050403020100⟩)
    [[], [true]] (by
      unfold Machine.forward Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel) (by
      unfold Machine.backward Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (x, n): (Ey (Ez ((((2*n=x+y+z) & (TB[x]=@1)) & (TB[y]=@1)) & (TB[z]=@1))))
def m8 := table 2 0xf3fbf8ee80135e39401edd002000000181438000c0c8d13 ⟨8, 0xbcbcbcbc5ab6659d5a9b3a860788bcb49cb65aa9bc7bbc7a3abb3aaf3aba3a9f3ab93a965ab365b89cb65aab3a9f65aa5a9b659d9c9b5aab3a5465535a9765b79c975a993a913aaf3a9f3ab13a9165905ab63a863a9f55aa3a8655aabc98bc9abc497e4707bc2abc3ab5398d07882ab43a863a9f3a9f3a9f5ab33ab23aa03ab1428195943ab03aaf6062465fbcaebcaca5727374bcadbcacbc6dbc6d465fa5723abc65bcbc6d2a6d6c6b5aab3a8665aa9c9b5aa9a4a342403aa83a9f3a9f3aa73a643aa64644a5725abc65bc1d1ba4a33aa23a663aa13a923aa03a9f3a9f658573726062603a615f2624488f9cbc5abc5a9e659d9c9b5a6abc79bc9a6c565a995abc3abc3a543a963a9665537e4773746062603a603a465f737246447143bcbc95944281bc98bc788b8a4281bc75bcbc3abc3abc3abc55bc5a973a543a963a96424095943a933a923a915590488f606289bc15bc3a8e398d3688108c3e3c8b8a898815873a865585413f4170bc77bc84bc41bc4141703e3c787c4170bc83bc51bc50bc824170306f4281413f3a80397fbc32bcbcbcbc7e47bc17bc7d3e3c787cbc7bbc6dbc6dbc7a6062615f605e5d5b5c24274a2624bc4948474644454327252624232122201f1e6968302e1c1abcbcbc79bc7857174240bc77bc76bc75bc19413f3e3c3d3bbc3273746062603a603a6cbc5abc3abc3abc465f7372464471433abc65bc5abc14bc41704170306f2f2dbc6e2a6d6c6b5a6a1d1b69683a673a663a6465634847606258bcbcbc2abc15bc615f605e5d5b5c243abc55bc3abc39bc5a591412580fbcbcbcbc57172abc15563a545553bc52bc51bc50bc4f3331302e2f2d1d1bbcbcbc4ebc4dbc4c1c1a191718160d0bbc4bbcbc0c0a0908274a2624bc49bcbc36bc10bc07bcbcbcbcbc484746444543bcbc2abc15bc14bc4240413f3e3c3d3b3a38393736351034bc323331302e2f2d072cbc2bbc292a28272526242321222011bc10bc07bc06bc1f1ebcbc03bc02bc1d1b1c1a1917181615131412110f100e0d0b0c0a0908bcbc0705060403010200⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m8_spec : m8.Recognizes (fun v => (∃ x_y : Nat, (∃ x_z : Nat, ((((2 * v 1 = v 0 + x_y + x_z) ∧ (wordTB.get (v 0) = 1)) ∧ (wordTB.get (x_y) = 1)) ∧ (wordTB.get (x_z) = 1))))) :=
  m7_spec.project m8
    (pairCover 3 1790 ⟨8, 0x4d4c055404086f5f567a96951a182f16151a181917161596161555537a5553a7a6754f567a0c4f5553a7a67556544f0ca7a675545553257a282f32303331bdad28232f32303331655ebdbd239a3331bbb3b2b19c655e32302fbd3331504e04504e0b4d4c0504504e0b4d4c0504504e5404504e4d4c504e0bb2b19a33319b9a64bb9cb363655e642f3230655e333132309b64655ebbb3b2b1bbb363655e32309cb2b1b363bb2f9c655e2f9c3230655e9a33313331323064633230333132304f4f2554555325bda7a6783e7a252224256f085f4f25567a0c254fbd2271085f567a0cbd7522bd5f5654a7a64f565455537aa7a65553567a55530c255654555374bdbdbd4f56540cbdbd75227471bbb363b2b12fbd85961615951a182f94191716151d1f1b1a181917161596951a18941917161596952f1a182f951a182f9419171d1f1b1a1816159b9a6433312f96951a18941917962fa7a656544f555374a7a656544f2555534f7a255553a7a6a7a6754f56544f255553745553744f567a0c2554a7a6565455534f5654a7a6a7a6754f0cac7f275553a7a6555375747a0ca7a6754a4f56540ca7a67579a9a456544f79567a55530c254f0e0c2f32309a333132309a33312f655e2f9c3230655e33313230b88c8bbbbdbd9c655ebb9cb3b2b19a3331b3636463afae616463bdad2e2c2d2b3331323029bd2823bd2f32309a333133313230653230655ebd5e646329bdad6463bd5eb72f2fbb9cb3639b64655eb363b2b1bd2dbd2b3331bd29bd23bdbdbd6a93912f9c3230659b646333313230655e655eb363bdbd5eb2b1bdbd29a7a656547a49bdbd5c595b4342253c504e4d4c504e0d0b3c4d4c06050454504e4d4c504e0b043c54504e0b3c4d4c06050455534f565425504e4d4c4f504e0b54bab9babc6ab5b6672f9c655eb4bbb363b2b1b72f2f9c655e9b9a6433319a33313230bb9cb363b2b19b9a643331655eb363b2b164633230655e33313230655e6eb72a8f8ebc2f9c655ebb9cb363b2b1b72f399b9a64633331655eb3636a353666b2b16463903889868785378a8987859d669b9a6433318a99382f2f9f6d5e2f9c3230655e3933313230384f565455537a55534fa7a65553567a25567a0c254f0c4f45a1a0464479a7a655537574bdbd3e4f56540ca7a655537574bdbdbdbd7522727471bd0a0c08bd5fbd8027bd3e567a55530c254fbdbd75227471bd256f795654a7a655537574bdbd0e0a0c08bd5fbdbdbdbdac7f567a55530c25bdbdbd752274718f8e92908f8eb76a92908f8eb72abd91b98d9391bdb8b72abd8bbabcb69c655ebbb3632f399b9a643331655e6a353666b2b16463bdbdbd6e6c6d5ebdbd8898879737353634211e201c96951a181d1f1b94191716158a99382a2f983496952f1a182f2f94191716151d1f1b1a18191716158a99382a2f96952f1a182f9419171a18aaab76ac8027777c4ba9a45654a2a7a679a9a45654270e4a55537a55534fa7a6a85553752674567a570c25ac80ab817f8070a3484a79a9a45654a7a6a84855537526747e7b7c2680274f0e7d0e5d5a5c0d595b067d0e494a5d5a5c0d594341425748555352414f79565457255849567a700c0e27777d79939f9e692f9c3230658f9d6a3666399b9a646333313933313230655e3230bd6ab5b6676db4625eb0bd60655eb363bdbd5e6967afbdaeb2b16463bdbd29bdadbdbdbd6e6c6d5ebd2dbd2b33313230bd29bd28655e6463bd23bdbd5e6e6bb72a9391b72a6a92908f8e939192908f8ebdbdbdbdb7bdb7acaaab76a4bd3331bdbd29bd7e7b7c26817f80704ba2a3487e7b7c260e494abdbd77bdbda547a445bdbdbd4ba1a2a0a346a9a45654a2a7a6a8485553752674bdbdbd27bdbd3c5140504e3c4d4c52414f5140504e0e0d0b3c4d4c0605045c0d413c54275241504e0b4d4c050437218a89888687858a898886878593919290bd2abd8d8f8ebd8cbd8b8a89bd88868785bd84bd83939f929e6e6c6d5e6b6869672f9c655e8f9d6a353666399b9a646333316e6c6d5e6b6869676a353666655e64638a99382a2f32308898879737353634211e201c96952f1a183933313230382a2f37342fbd4978bd3e5849567a57485553700c254f0ebdbdbdbdbdbdbdbd7673752226727471bdbdbdbdbdbdbd700a0c08256f817f8027777e7b7c267d0e4b494a48bdbdbdbd77bdbd796e6c6d5ebdbdbdbd0c08bd5f6b6869676a353666bd62bd5ebd61bd60655e6463bdbdbd5ebd821d1f1b9419171615211e201c1d1f1b1a18191716155d5a5c0d595b06434142403cbdbdbdbd4b4749454a464844bdbdbd43bd413e423f403d584956545748555327262552414f5140504e0e0c0d0b39bd2ebd2cbd2dbd2b33313230bdbd29bdbd28382a2f37353634bdbdbd2abdbd2fbd27bdbd2326242522bdbd3b3c3a3c4d4c0605bd04bdbd211e201c1d1f1bbd14bd12bd13bd11bd1a18bd19170e0a0c080d090b07bd10bd0fbdbd1615bd06030501bd020400⟩ ⟨8, 0xa0a0a0b09fa09f9fb0b086aaaaaaaa9d9d9b9b9d9d9f9fbab9b9b9b9b9bbbbbbbbbbbabababa91bababababab9b9b9b9b9b9b9b6b8b8b89b9dbbbbbbbbbbbb9f9f9fbabababababababab9b99d9d9d9b9b9d9db8b8b8b8b8b6b89b9ba0a0b1b1b1b1b0b0b0af9f9f9f9f9f9faab5b5b5b4b0b0afafafafafafafb4b4b4b686b6b686b6b6b6b6aab5b5b58d8db5b58d8db5b5b4b46b6bababb5b5b5b5b5b4b4b4b4b4b4b49fb0afafafb3b2b3b3b2b2b1b1b1b3b3b2b2b1b1b0b0b0b0afafb1afaf97b7b7b7b7afaf3a3aa09fa03ab1b1b0afb6aab6b6b686b5b69f9f9faab5b5b5b5b5b5b4b4a0a0b1b1b3b1b1b0b0afb0b0afafb3b3b2b2b3b2b2b2b1b1b1b3b2b1b0afafb0b0afb0b0afafaeaeaeacacaeae416dabababababab868686aaaa4170708686aaaa9b9ba89f9f9f9f9f9fa7a79fa79fa7a7a7a6a6a6a6a2a2a2a4a3a3a2a2a1a1a09fa09f9fa09e9d9d9d9b9b9b9b9bababababaaaaaaaaa9a9a9a9a7a7a1a192a192a8a8a7a7a8a8a89fa7a7a6a6a7a7a7a6a6a6a2a2a2a26664a6a6a6a6a2a266a1a19292a2a2a2a1a1a5a572a0a0a0a09f9fa09f9f9fa1a1a1a5a09f9fa09f9f9f659c9c9b9b9e9c9e9e9d9d9e9d9b9c9b6d6b6baaaaaa9b9bababab86aaaaadacadadacacadadacac4141416dadacababab86aa86aaaaa9a9a9aaaaa9a9417041abababab417041708686aaaa86aaaa9ba9a8a8a8a7a7a7a8a89f9f9fa2a2a8a8a89fa7a79fa7a7a6a6a6a6a4a3a1a09fa0a09f9fa0a09f9f9f9fa4a4a3a3a2a2a2a2a1a1a5a09f9a9a9a9e9d9e9e9d9b9b9b9e9e9d9d9b9b9e9e9d9d9e9d9d9b9b9c9b9b999999999662999a3a603a6060965f9393929292923a923a91913a9190918e8e8d8d8d8d8d8c8f8e8c8c8c89888889888786868586868580807f7f807f7f7f809898959495959494939292928191919190909594919090908e8d8e8d8d87878786868e8d8e8e8d8d888c888c8c8e8e8d8d88888c8c88888787888887878686989898989870888c8c8c8887888887878b8a8a868586868585888887878b8b8a8a86868585418441418383838383828270707b6d7b6d6d787c783f7b818181807f80807f7f8180807f7f82979696939392919190939392929191909797975496968e3a603a603a5a96969696969697965f939292939191909091909594939293933a9292913a91919090988f8f8f8f8e8e8d8d8e8d888e8d8e8e8d8d8c8c8c89878786868585868589888989888887878b8a86857e7e80807f7f807f81807f80807f7f8484848441414183838351518484844141418383838382828282413f3f7d7d7d7b7b7b7c7c6d7a6d7a7a7b7b78787c7c6d6d7a7a7d7e7b78787c7c7c7a4170417041417070414170706e6d6d6d306f6f6b6b6b6a6a41704141706f6f6b6a6b6a6a6f6a676767666669686867676666646469686969686463646363635959595959737474737474733a606c6c6b6b5a6a6a6c5a5a6a6a5a727367676664646367673a6666673a666464656463603a3a737372727372713a3a3a6666646465656363646563606062626262595a615f60605e5e5d5b5b605e5f605d5d5b5b5c5d5b5c3a3a545455555315545455535a5a59595a59585e605c55417070706e6d6e6e6d306f306f6f2d6b6a6b6b6a6a706e6e6d6d6b6b67677441417070707041704170706e6e6d6d6e6d6d6f6f306f6f6b6b6a6a6c6b6b6a6a73727169696868696968686767666667676666646463636464656363797879797878787877777776767777767675757978777619755748606262626259595a59595861615f5f60605e5e615f605e5d5d5b5b245b5c605e61615f60605e5e5d5b5c5d5d5b5b5c5c151556563a5454555553535455535657545555534a3a3a38383937373a3a38393937373a39373635353635344a4a4a49383a36363434342c2c2c2b5251525251515050515150504f4f5252515152525151505050504f4f4e4e4e4d4d4c4c4d4d4c4c4240413f4242404041413f3f383737373e3c3e3e3c3c3b35343535343441413f3f3e3e3c3c3d3d3b3b3535343433313333312c2c302e2f2d30302e2e2f2f2d2d2928292828322c2c2b2b30302e2f2d284a4a4a49493a3a3838393937373a383735364240413f3a3839373a3a3838393937373e3c3d3b363534363635353434484847474846464444454346444543484746444545432a333331313233312c2c2c2b2b30302e2e2f2f2d2d30302e2e2f2f2d2d29292828292a28284b4b1d1b1b13131312121d1d1b1b1c1a1a131312120f0f2727252526242427252624212725262427272525262624242122202323212122222020151513131414121215141211110f10100e0e110f100e1b1d1d1b1b1c1c1a1a13131212151313141212191917181816161917181816100e0e11110f0f10100e0e1e1f1f1e1e0705050705050404010d0d0b0b0c0a0a0d0d0b0b0c0c0a0a070505060404070705050606040409090808bc030101000303010102020000⟩ ⟨11, 0x212425c05e221242667ccf212426f0de0212427746e7212426ed5d9212426e7dce3f47ea59cb343e87e63cb7212427746e721242667ccf212425c050921242667ebd21242667ebc21242667cf421242667ebc21242667ccf3f47ea59da943e87e5c4ca3f47ea9fd3e43e87e63cb7572426684d0234466add5a51ca36b356536a6d2fe63f234466add5a51ca3700e0034042667ccf59442717dfc21242667ccf572426fe5fc21326b7eefc212426fe5fc92e4277dcd02124274fdfc2344677aefa51ca3705e0a340426fbdf75944271edf636a6d26855c3786ef4f69d35c426accd09384274e5fc21326b4a69321242667ccf92e427494cf2124277cccf7967ea59cb32344663ec7c03c0da42c840180330ce1906607a4138901803346e1903c079c4c490180330ce8303c07a23c250180334168103c07a1e43b01803335e6a3f47eb1268043e87e5c6b13f47eb3f67a43e87f586af3f47eb1267d43e87e5c4ca3f47eb3de7a43e87f566ab3f47eb3ce7843e87e5dcba3f47ea9fd3e212425c03803f47ea59da9212425c067c3f47ea9fd3e2124261a4333f47eb51ea221242628c5021242628c5043e87e845083f47ea59cc6212425c067f3f47ea62cc421242686d0c3f47ea59eae212425c067c3f47eb56cc421242608c103f47ea5fcbe2124269141c03c079c4c2c0180330ce5e03c079c4b8901803335e6a03c07a1e43b0180330ce1903c07a1c4370180333065f03c079c4c280180330ce5e03c07a134250180332ee5c03c07a0cc180180332de5a2124275febf2124272b6559692d3126803f47ea82d1f9692d33f67a3f47ea8f51d9692d33ce783f47ea8d51921242722e442124272b655224eb6acef85958c317e2e3f47eb12624aaa87e5c4b83f47eb1262b43e87e5c4b85487eb13e2443e87e5c4b8504a0714e2858cac6a654b4fc7eb13e2455a87ea4cb83f47eb1262443e87e5c4b835ceb6b0e2134042667ef6224eb6b0e215958c3196f735ceb6b0e2121242667ef63f47ea59cb3572425c03803f47ea59d48212425c03805487eaa34b3212425c0380504a06a96c651ca364047f4fc7eaa34b3594427133807967ea59cb3570ade3ec7c3f47ea59cb3340425c03803f47ea59cb3212425c038003c079c4b890180330ce1903005dc33850180330ce1851ca36b5569212426fe63f2344670be3351ca3700e00224426accd059442717dfc51ca370860f572426fb63e23473706e0c51ca3705e0a5724266855c570adf0961135c426accd0340426fe5fcaa954f14eca504b86d059fa9f2d3126245bab72cf59d9692d3126245b27ea82d059692d31262b3f47ea82d05a8f2d313e243f47ea82d052124275febf572426fb5f69692d3126243f47ea82d052344677aef451ca3705e0a224426fc5f75944271edf6212425c06f321242667dd32124269d380212426e95d1212427746e743e87e8450821242667dcb43e87e846f2212426e4ccf43e87f78ef021242667ccf43e87f77d083f47ea59dad43e87e5c4b83f47ead65ab43e87f776ed3f47eb766eb43e87f756e99692d2eb5d53f47ea89d1321242667dcb21242667dd3212426e4ccf212426e95d121242667ccf212426e4ccf21242667dd021242667ccf212426e7dce212427746e7212426e95d1212426e7dce212427746e7212426fe5fc2124275a6e621242667dd32124275deb4212426e95d12124275a6b42124267d4f421242772ee4212425e1bc33f47ea59daa43e87e5c5b03f47ead4cb343e87ed7dae9692d259dad3f47ea89d139692d2d65ab3f47eaf45e79692d259daa3f47ea89de69692d2d4cb33f47eaf2de49692d259cb33f47eaf1d13a9f2d259d485bab72d35a5a8f2d2a34b35b27ea89d1351ca3771ee2212425e1bd323446768ee151ca35e43c7224427676b3594426523c359ca37706df234466fd60e51ca36b556921242667d8e2347376f6dd59ca3705e0a51ca37706df572426fb63e570adf0be16234736ac5572347376f6dd51ca3705e0a20a4276e6bf594426f9df65724275febf570adefd5f92124275febf340426fb5f6234736ac55759ca3700e002124275a6b457242667ccf2124275a6db21242667ccf35c4276c6b421242667ccf57242667ccf570adec6d8c21242667ccf340426784f02344676d6d951ca36b35652244276c6b4594427194cf21242667d8e212426784f035c426b0ccf212426784f059ca376b6d5234466add622347376a6d359ca36b356557242759eb3570addf33e521242759eb3340425e1bc351ca35f23e3572425da598234735ef3dd51ca35ee3db572425d76d7570adefd5f935c425d63ae340426fb5f651ca376b6d557242667d8e2347376a6d351ca36b356520a427696b4594426b1ccf5724275a6b4570adeadd5a2124275a6b434042667ccf21242759ecf212425e1bc335c427676b3212425e1bc3570adf68ed0234735e53c957242759ecf570addf33e535c427676b3340425e1bc323473766ecc51ca35e43c720a42765eb3594425e2bc351ca36b356557242667d8e3f47ea59cb3aaa87e5c4b8aa954ea9551504b86d45a7a9f2d259cb35bab72d35a59692d259cb35b27ea89d133f47eaff5feaaa87f526a4aa954f14eca504b86d45a73f47eaff61343e87f526a45487eb02dfe43e87f526a4a9f2d3126245bab72d35a59692d3126245b27ea89d1351ca36b356543e87e845a4234466add6258cac6d1da2224426b0ccf55a87f15508504a0704e0858cac764ec84fc7eb02dfe55a87f63ea49692d31262b3f47ea89d13a8f2d313e243f47ea89d13234736ac557564ac6d1da220a426ab4cf55a87ed0d083f47ea59d4843e87e5c4b85487eaa34b343e87e5c4b8504a06a96c658cac6a654b4fc7eaa34b355a87ea4cb89692d259d483f47ea89d13a8f2d2a34b33f47ea89d132124267e4fb43e87e845089692d29fd3e3f47ea89d139692d25fcbe3f47ea8ad1401803294d2901803299d320180319cc0001803199b49018031ff34d018031a3b46018031a2b440180319eb3c0180319cb3901803199b339692d259eae3f47ea89d279692d356cc43f47eb33e6621743d27d0e21694927a5121743d27d0e21642d27a4f21242628c502124267d4f42124267d4f4212426714de212425c038021242667cf421694927a5121745927a4e2124267d4f443e87f3bd1b21242667ebc43e87e845383f47ea59cb243e87e5c6c59692d259d063f47ea89d1321242761ec2212426fb5f62124267d4f421242723e462124275fec4212426fb65721242761ec22124272b65521242760ec021242720e4021242670ce0212426714de2124275d6b921242667ccf2124275febf212426fb5f621242667ccf21242667cf421242667cf121242667ebe21242667cf121242667ebd21242667ebc212426fe5fc2124275a6bb21242667ce62124275d6b92124267d4f42124275c6b72124267e4fb2124275a6b421242667ccf2124275b6b52124266fcde2124275a6b421242667cf421242759eb3212425e1bc321242759eb2212425e1bc3212425c053a21242667ce6212425c03802124267d4f421242667e5943e87e845232124266fcde43e87e90d203f47eb2965143e87f526a421242667dc943e87e8452321242667ccf43e87e9cd383f47ea59cc643e87e5c6b13f47ea62cc443e87f586af9692d29fd3e3f47ea935253f47ea59eae43e87e5c4ca3f47eb56cc443e87f566ab9692d259cc63f47ea89d3d9692d262cc43f47ea9e53b3f47eaff65443e87f526aa3f47eb2965143e87f54ea89692d3126803f47ea89d3d9692d33f67a3f47ea9e53b3f47eb25e4a43e87f53ea69692d33ce783f47ea8ad149692d3126a53f47ea89d279692d3126243f47ea9352521242667ce343e87e84542212426714de43e87ea0d402124266ecdc43e87f3bd1b3f47eaff5fe43e87f526a49692d3126243f47ea89d1321242667ccf43e87e845083f47ea9fd3e43e87e5c4b89692d259da93f47ea89d279692d259cb33f47ea935253f47eb51ea243e87e60cc03f47ea59cb343e87e5c4b89692d259cb33f47ea89d133f47ea5fcbe43e87e5dcba3f47ea59cb343e87e5c4b79692d25b4b53f47ea8ad149692d259cb23f47ea89d1251ca354628baaa87cdf288234734e61cb58cac4e41c720a424e31c155a87ce21bea9f2d1e23e75bab7257caea8f2d1eabc45b27ea55cab212424e09c1aaa87cdf1be212424e09c143e87cdf1be94a78cdd9093c678e4d109572425e1bc3234465f33e521326a4cc98212426fb5f692e4264b3ae2124274c5f651ca35f0be036a6d2fb63e234465ed49451ca3705e0a340425d73ae5944271edf6212425d73ae572426fb5f63786ef50ea021326b4a69336a6d26855c3786ef4be9635c426accd09384274accf21326b4a693212426fe5fc92e427494cf2124274fdfc3c678e4d1093c678c849092132680600c2124240600c92e4240600c2124240600c2344670be1651ca36b3565340426684d0594427194cf36a6d267d8e3786ef4f69d35c426b0ccf9384274e5fc21326b4de9a212426fb5f692e4274cdf72124274c5f67967eb126242344663ec7c51ca36b356536a6d267d8e234466add5a51ca36b356534042667ccf594427194cf3786ef4be9621326b4a69336a6d267d8e3786ef4be9635c426b0ccf9384274accf21326b4a69337e6fe8450892e427494cf37e6ff48d0857242667ccf234466add5a51ca36b3565514a26845a421242667ccf57242667ccf234466add5a508726d1da234042667ccf38a6ff1550821242667ccf4f06fe8450851ca364047f514a26845a42344663ec7c508726d1da2340425c038038a6ff15508212425c03804f06fe845083786ef4868f20e6e248c9036a6d30e6253646c647c8e35c4270ee1c35a41e46b9b018030d111c674ce8700e003c0d80600c1702e00600c0660780600c1702e00600c2344670fe8e22c455d0ba03404270e61c20241dcf39b03c0da42c841702e30ce1906607a413891702e346e1959ca364047f234466add6251ca36b356521242667d8e234735c838f59ca36b3565234466add6251ca36b3565224426b0ccf594427194cf212425c038057242667ccf7967eaff5fe23446701e0251ca36b556936a6d2fe63f2344670be1651ca3700e00340426684d059442717dfc3786ef4668b21326b4568936a6d2fbdfb3786ef4468735c426fc5f7938427435f6572426fbdf7234466fd5f9212426fbdf7572426fb5f6212425d7464212426fb65721242631c6221242742e84212425d745d212426fb657212425d73ae2124272b6552124267e4fb212426fe5fc21242667ce3212426fe64e212426714de21242726e4c2124266ecdc21242723e46212425d746443e87dd545c21242631c6243e87e30c60212425d745d43e87dd545c212425d73ae43e87e2dc5a2124267e4fb37e6fe845082124267d4f437e6ff3bd1b03c079c4c491702e30ce8303c07a23c251702e34168147a8f6a25433f47ea89d1303c07a1e43b1702e335e6a47a8f52ea5c3f47ea8ad143f47eb12680212425c067f3f47eb3f67a21242686d0c21242667e5937e6fe845232124266fcde37e6fe90d203f47eb1267d212425c067c3f47eb3de7a21242608c103f47eb3ce782124269141c2124267e4fb21242667ccf21242667dc937e6fe8452321242667ccf37e6fe9cd3821242628c5037e6fe845082124261a43337e6ff3bd1b21242667ce337e6fe84542212426714de37e6fea0d402124266ecdc37e6ff3bd1b212425c041f37e6fe845422124260ec1c37e6fea0d4021242608c1037e6ff3bd1b2124273ae7420e41dcdb9b2124270e67620e41dcdc4e2124273ae7420e41f39e7221242738e7020e41f37e6e1f23e60cc1808c11a1f43d714e29c4b890b01621d439212425c052437e6fe845232124269141c37e6fe90d20212425c053a37e6fe84523212425c038037e6fe9cd382124270e66d20e41dcdc582124273666320e41e2b4551f23e61e43b08c119cb39603c079c4c2c1702e30ce5e03c079c4b891702e335e6a47a8f51e6693f47ea89d2747a8f7342653f47eb33e662124270e66520e41dcdc4e2124273266320e41e25c4a2124273166120e41e2144103c07a1e43b1702e30ce1903c07a1c4371702e33065f018031d4432018032554ce01803218c3001803266ccc704e09c0b812d65a9fabf4212425c041f21242667db62124260ec1c212426da5b3212425c052421242667ce62124269141c2124266ecdc21242667ce321242667db6212426714de212426da5b32124261a4332124266fcde2124266ecdc212426714de2124267e4fb2124267d4f4212426da5b32124267e4fb03c079c4c281702e30ce5e03c07a134251702e32ee5c03c07a0cc181702e32de5a01803217c2e018032554aa21242628c5021242667ccf21242667dc921242667ce621242667ccf2124267d4f421242686d0c2124267e4fb21242667e5921242667ce62124266fcde2124266ecdc2124267d4f42124266fcde1fa3f47e0fc705089c0c2121a5bdbb3f676f1bddb46e2d65a9fabf48db1b235c6a212426fbe58212426fb657212426fbdf72124272b6553f47eb29651212426fedfd21a435bb37676f17ddb45e3f47eaff654212426fee533f47eb296512124272864f212426685b7212426fe64e212426dace421242726e4c3f47eb25e4a21242724e4821242670ce021242723e4621242722e44212426fb5f621a435bb3ed76eedddb3b621242721e4221242720e40212425e1bc3572425e1bc3212425dabc1212425da3b435c425df3b5212425da3b451ca36b3565212426fe63f234466add6251ca3700e00224426b0ccf59442717dfc212426fbdfb212426fb5f635c426fc5f7212426fb5f651ca35f0be0212426fb63e234465ed3d951ca3705e0a224425d63ae5944271edf6212426684d057242667ccf57242667ccf570adf0961121242667ccf340426fe5fc3f47e9e23c4aaa87f1c638aa954debe3c504b8658cb03f47e9e23e743e87f1c6385487e9eabc443e87f1c638a9f2d1e23c45bab7257cae9692d1e23c45b27ea55cab504a05ebbd658cac71de3a4fc7e9eabc455a87f1ce389692d1e23e73f47ea55caba8f2d1eabc43f47ea55cab52ef3546bcc4f478c84e343d8f3546bcc5cc7748ce3552ef3546bcc3c678c84e3451ca35e43c7572425e1bd33f47e9e23c443e87f1c6389692d1e23c43f47ea55cab570added4942347371be36572425d73ae570adefd5f9212425d73ae340426fb5f651ca36b556957242667d8e570adeadd5a2347370ae14234736b456751ca36b356557242667d8e570adf0961135c426b0ccf340426fe5fc51ca35f0be043e87dd53df234465ed3d958cac5ddbba224425d63ae55a87dec3aa234736ac55751ca3700e0020a426ab4cf594426ffdfc234735debbc564ac5ddbba20a425dcbae55a87ddc3aa4f478c84e343bc7755bbd035ceb40600c3404240600c5ccf3ce6bce3d8f3546bcc234735debbc59ca3705e0a20a425dcbae594426f9df6212425d73ae212426fb5f635ceb5d63ab340426fb62c5cc7748ce3552ef3546bcc224eb40600c5958c00600c3c678c84e343c678c8490935ceb40600c2124240600c2344670be3351ca36b3565224426accd0594427194cf21242667d8e212426fe5fc35c426b0ccf212426fe5fc20a412b2631594ec6b1e2221242667ccf212426fe5fc224eb6b0e215958c317e2e35ceb6fc62d212426fb62c212425d73ae43e87dd53aa3f47eb12624572425c03803f47eb1262b212425c03805487eb13e24212425c038051ca36b356537e6fe845a4234466add62508726d1da2224426b0ccf38a6ff15508504a0714e2851ca364047f4fc7eb13e245944271338021242667d8e21242667ccf35c426b0ccf21242667ccf57242667ccf570adeadd5a2124270e62520e41dcdb9b35c4270ee1c20e41dcdb9b7967eb12624570ade3ec7c3f47eb12624340425c03803f47eb12624212425c038021242667ccf34042667ccf234736ac557394726d1da220a426ab4cf38a6fed0d0820a412ab623594ec6b1e2221242667ccf37e6fe8450835ceb6b0e213806fe84620234735c838f394726d1da220a425c638038a6fed0d08212425c038037e6fe84508212425c03803806fe845080180308e11c6fcdf4770ed03c0780600c1b42e00600c03c079c4b891b42e30ce1951ca364047f57242667d8e570adeadd5a234736ac557234735c838f51ca36b356520a425c6380594426b1ccf59ca36b3565234466add62234736ac55759ca36b3565572425c0380570adeadd5a212425c038034042667ccf234736ac55751ca36b356520a426ab4cf594426b1ccf57242667d8e570adeadd5a35c426b0ccf34042667ccf0180308e11c674ce8700e00180308e11b674ce8700e003c0780600c1702e00600c03005c0600c1702e00600c2344670fe1e22c455d0ba02244270ee1c20241dcf39b2124270e61c20e41dcdb9b20a4130de1a202401cc39703c079c4b891702e30ce1903005dc33851702e30ce18018031d43a8018032554aa212425c038021242667ccf21242667ccf21242667ccf556aa954aa81be37cefaa23e4805001ff1d63a8fa1f33bc78cff1fd1ca37cf69df3f47eaff5fe572426fedfd570adf0be162347370ae143f47eaff613212426fedfd5487eb02dfe212426fedfd572426684d0570adf0961159ca370860f234466fd60e23473706e0c59ca3705e0a20a426fadf7594426f9df6504a0704e0851ca3703e064fc7eb02dfe594427025fd2124266855c212426fe5fc35c426accd0212426fe5fc572426fbdf7570adefd5f9212426fbdf7340426fb5f67967eaff5fe570adf01e023f47eaff5fe340426fedfd234736b456751ca3700e0020a426b24d0594426ffdfc3f47eaff5fe212426fedfd212426684d0212426fe5fc212426684d0340426fe5fc572426fbdfb570adefd5f935c426fc5f7340426fb5f621a435bb37676eedddb3b6212426fbdf7212426fb5f620a412fadf4594ec6f9df2018032f5df101803294536018032f85ef018032f75ed018032f5dec01803294536018032f5deb01803299d320180312fa5e01803137a472a4544a814f2ce5993a255018032f5deb018032945283c678cfe9fd1be37cef9df216c6927b19216cc927b31018031985ea0180308590b216cc127b2f21642d27a4f0180308590b0180318d40b0180319940a018031985ea01803137a47018031a424a217776ee5db1fa3f47e0fc018031245e91702e124325018032a2a481702e19232347a8f51e31f3f47ea89d1347a8f58f31d3f47eaf45e747a8f51e3133f47ea89de647a8f588a3c3f47eaf2de4630c5d8b24f65ccb59632b47a8f51e23c3f47eaf1d13217776ee5db21642d27a4f212425c05e243e87e84508212426f0de043e87eefdde654ca594327217776ee5db212426ed5d943e87eec5d79692d2eb5d53f47ea82d05212425c038043e87e9cd382124267add421242667dd3212426824f5212426e95d121242667dd0212426784f0212426e7dce212426e6dcc21242667dcb212426785ca212426e4ccf212426e45c721242667ccf212426e34f0212425802ff212426764ec9b76fadedbc21a4348610c2124267acf52124267d4f421242510af9212426765c52124257ba21212426e25c321242510a21212426e14ec0c82cc590b19b736e6ccd92124266adc121242513a27212426e05bf21242584b081562a8548a89b76fadedbc212426dddba21242581301212426dcdb8212425da3b4212426685b721242667db6212426dace4212426da5b32124267e4fb43e87dbfb7f212426685b221242667ce6212426684d02124267d4f42124267d4f443e87e07c0e3f47ea5cdb143e87e5c5b03f47ea65cb943e87ed7dae9692d259dad3f47e91d23a9692d2d65ab3f47e98e31b3f47ea64cc843e87e5c4b89692d259daa3f47e91d3129692d2d4cb33f47e98830f9692d259cb33f47e986a3a3f47ea5ccb943e87e63cb79a33451bad85d6afd752e9abb3455da375d08e12ca591be37cefaa2adb5b15f56b51ca340600caaa87c0600c1d63a8fa1f39a33451bad81ca37cf69dfabb3455da372347340600c58cac40600c20a4240600c55a87c0600c018031242481b42e1242485cab9171ae2504b86d45a75bc8f51e23c5bab72d35a547a8f51e23c5b27ea89d13a8f2d00600c5b27e80600c51ca364047faaa87e845a4234735c838f58cac6d1da220a425c638055a87ed0d08a9f2d259d485bab72cf59da8f2d2a34b35b27ea82d051be37cef9dfadb5b15f56b2124240600caaa87c0600c212425c0380aaa87e84508aa954ea9551504b86d059fa9f2d259cb35bab72cf59d9692d259cb35b27ea82d0559ca36cad94234466add6251ca36b35652124267859c234736c8d9059ca36b3565234466add6251ca36c4d88224426b0ccf594426cdcf051ca36cd599212425da598234466bb59751ca35ee3db224426b74d3594426cb3b42124266855c21242667ccf35c426accd021242667ccf51ca36cad9457242667d8e570adeadd5a234736c9d92234736c8d9051ca36b356520a426c7cf5594426b1ccf57242667d8e570adec6d8c35c426b0ccf340426784f059ca36bcd782344655b2d451ca3569ad22124267658b234736b957159ca3566acc234465642c751ca36c358522442562a21594426c54ec5724267acf5570adeadd5a2124267acf534042667ccf234736ac55751ca36c4d8820a426ab4cf594426c3cf05724266ad83570add5b2b535c426c04d534042513a272347355a2b359ca36c358520a42557221594426c24ec2124266ad8321242513a2735c426c04d521242513a2757242669cd3570adde03bf21242669cd3340425da3b4234466c158151ca3566acc224426c04d5594426bfa2721242669d6f212425da3b435c426b74d3212425da3b4572426684d0570adeadd5a212426684d034042667ccfadb5b15f56b580bb976aec9a33451ba375d6afd752e99a33451ba375d08e12ca599a33451bad84708e12ca59abb3455da374708e12ca5951ca340600c5724240600c2124266acd557242513a27570add6457e234736bed7c57242510a21570adebdd7a21242510a21340426764ec51ca36bcd7857242513d77570adebb575234736ba573234736b957151ca3566acc20a426b84d559442564a2757242669d6f570adde03bf35c426b74d3340425da3b41be37c6f0deadb5b15f56b3f47e80600caaa87c0600c5487e80600c43e87c0600c59ca36b5569234466add6251ca36b356543e87dbfc7e234736b456759ca36b356520a426b24d0594426b1ccf234466add6258cac5c738d224426b0ccf55a87e3db7f5724266acd5570add5b2b52124266acd534042513a27234736b055f51ca35ee3db20a426af4d3594425d83b41d63a8748e89a33451bad81ca37c720deabb3455da37504a040600c58cac40600c4fc7e80600c55a87c0600c5724266855c570adeadd5a35c426accd034042667ccf234736ac557564ac5c738d20a426ab4cf55a87dc5b7f3d878d469095cc78c8c9094708e11ba373e47c553aa64f478c849095cc78c8c90952e78d4690994c78cda1093c72a253c973c0780ef9df94a78cdd9093c0782519df556aa973aca546780efaa23e47c5611a03ec7d4fa1f34f478c849093dc7814c1df1202684c8981c2385d2ba512a2404a08f1c238645ba551ca340600c2124240600c2244240600c5944240600c59ca354628b234465f34ad51ca35e43c7212425e1bd3234734e61cb59ca35e43c7234465f34ad51ca35e43c7224425e93c3594426523c33e47c553aa6556aa973aca7967e80600c2344640600c3c678cfe9fd3e47c5611a02124240600c5724240600c212424e09c1572425e1bc3aa954c0600c504b840600ca9f2d00600c5bab700600c9692d00600c5b27e80600c3f47ea5ccb9aaa87e5c4b8aa954ea9551504b85702df3f47ea5cd5043e87e5c4b85487eaa54b943e87e5c4b8a9f2d259cb35bab716dada9692d259cb35b27e91d23aa8f2d00600c3f47e80600c504a06a754d58cac6a654b4fc7eaa54b955a87ea4cb89692d259d483f47e91d23aa8f2d2a34b33f47e91d23a1202404788f1e03bdd3ba60180329ad340180329452801803124545018031242720180312424801803137a470180312434a1702e1243ff018031a424a1702e1febfc47a8f6a25433f47ea93525212425c041f43e87e845422124260ec1c43e87ea0d409692d29fd3e3f47ea82d050180312452a1702e12427201803125a4a1702e19fb3e47a8f51e2683f47ea89d3d47a8f5332653f47ea9e53b212425c053a43e87e8452321242628c5043e87e9cd389692d25fcbe3f47ea8d51901803294d37018032945360180329ad3401803299d3201803298d3001803297d2e018031a2b44018031a424a0180312fa5e01803124248018031febfc0180312fa5e21242681d0221242667ccf21642d27a4f21694927a5101803085d2d01803085b5e21694127a4e21746127d1701803085d2c01803085d2b21745927a4e21744527d1021a435bb376216da4853f80180312452a0180312427201803125a4a0180319fb3e0180312434a018031243ff018031a424a018031febfc01803137a4701803125a4a0180319fb3e018031a424a01803294d2901803294528018031242480180312424821743d27d0e1fa3f47e0fc0180312fa5e1702e12424847a8f51e3113f47ea89d2747a8f51e23c3f47ea93525018031febfc1702e12fa5e212425c052443e87e845232124269141c43e87e90d209692d259cc63f47ea82d1f9692d262cc43f47ea8f51d2124261a43343e87e8e51b9692d25b4b53f47ea8d5191be37cef9df9a33451ba372124240600c43e87c0600c018031242481702e12424847a8f51e23c3f47ea89d1301803137a471702e125a4a018031242481702e12424721746127d1721745927a4e47a8f520a403f47ea8ad1447a8f51e23b3f47ea89d12212425c038043e87e8450821744527d1021743d27d0e21242686d0c43e87e85d0a212425c050943e87e845079692d259cb33f47ea82d059692d259d063f47ea82d059a33451ba374708e12ca599b73aa6cce921a5bc8616e9b736e6ccd92d65a8b49689b736e6ccd921a4348610c9b736a6ccd821a4348610c2124267ad0421242667ce621242681d022124267d4f421242667ce321242678501212426714de212426804ff2124267f4fd2124267e4fb2124267d4f421242679cf22124267ccf821242513a272124267acf521242667ccf21242667ccf212426784f02124267bcf62124266fcde2124267acf521242667cf42124266ecdc21242679cf221242667cf1212426784ef21242510a21212426764ec21242512a24212426774ed21242510a20212426764eb0c8190310629b73aa6cce921242669ce8212425da46821242669cd321242633c66212426684e721242667ce621242672ce42124266ecdc21242667ce343e87dbfc1e212426714de43e87e0dc1a21242670ce02124266fcde2124266ecdc43e87e07c0e0c8190310629b736e6ccd92124266acd521242513a270c8190310659b736e6ccd90c818c310619b736a6ccd82124266bcd621242515a2a2124266acd421242513a2621242669cd3212425da3b421242669cd2212425da3b41be37c6f0de9a33451ba373f47e80600c43e87c0600c212426684d021242667ccf21242667ccf43e87dbfb7f01803104a1c018032554ce0180310d21901803266ccc3f47ea5cccb43e87e5c4ca3f47ea64cc843e87e63cb79692d259cc63f47e91d2679692d262cc43f47e9322633f47ea61cc243e87e60cc09692d25fcbe3f47e91fa3e9692d00600c3f47e80600c3f47ea5ccb943e87e5c4b89692d259cb33f47e91d23a3f47ea5ecbc43e87e5dcba3f47ea5ccb943e87e5c4b79692d25b4b53f47e91fa3e9692d259cb23f47e91d2394708e11bad83c678cfe9fd5ae8e15da373c678cfe9fd580afd5f2bd556aa954aa85788e15da375cc78e561fd3c678c849ae3c678c8490952e78d469093c678c849093c678c849095867c5611a0556aa973aca3c0780efaa23e47c5611123ec7d4fa1f33d878d469093dc7814c1df3c678cf12993b4768ec9d952e78cf59e23b4768ec9d94708e11ba375867c553aa64708e11ba374f478cfe9fd4708e11ba373c678cfe9fd3bc78d5b9095cc78ce690952e78d469094f478c849093bc7755bbd05ccf3ce6bce3e4805609053ec7d4fa1f33bc78d5b9093dc780f69df3c678c849093c0780ef9df52ef3546bcc3c2780efbc21202404788f4043bdd3ba61202404788f1d8385d2ba51202404788f1c2385d2ba5114224440871c2385d2ba43c678c849ae5867c5611a051ca340600c5724240600c2347340600c51ca340600c5cab90e79ce504b8658cb05bc8f4e19c35bab7257cae47a8f4e19c35b27ea55cab51ca354628b572425e1bd3234734e61cb51ca35e43c720a424e31c1594425e2bc33f47e80600c5724240600c5487e80600c2124240600c59ca35e43c7234465f34ad51ca35e43c743e87cdf288234735e53c959ca35e43c7234465f34ad58cac4e41c7224425e93c355a87d419be572424e09c1570addf33e5212424e09c1340425e1bc3556aa954aa83c678c849ae5cc78e561fd52e78d46909504a040600c51ca340600c4fc7e80600c5944240600c572425e1bd3570addf33e535c425e93c3340425e1bc3234735e53c9564ac4e41c720a425e33c355a87ce21be47a8f4e19c33f47ea55cab01803104a09018032554aa212424e09c1212425e1bc35867c553aa63e4805609054f478cfe9fd3bc78d5b9097967e80600c570adc0600c3f47e80600c3404240600c3f47e80600c2124240600c212425e1bc343e87cdf1be53478c849ae542a8254c9c51ca340600c36a6d00600c3c72a253c973c678c849093786ec0600c2132680600c556aa973aca53478c849ae5cc78c8c90952e78d469092344640600c51ca340600c3404240600c5944240600c542a8254c9c3c72a253c9794c78cda10994a78cdd90936a6d00600c3786ec0600c35c4240600c9384240600c7967e9e23c42344654328551ca35e43c736a6d1e1bd3234465f33e551ca35e43c7340425e1bc3594426523c33c0782519df3c678cf11e22132680600c37e6fc0600c92e4240600c37e6fc0600c3786ee514a121326a5049f36a6d1dabc13786ee4f49d35c425df3b59384264dbb421326a4cc9837e6fdd53aa92e4264b3ae37e6fe4abaa3e47c5611a0556aa973aca5724240600c2344640600c3c678c849093e47c5611a03c678c849094f478c849092124240600c5724240600c51ca340600c514a240600c3404240600c38a6fc0600c572425dabb5234465e03bf51ca35f0be0514a25d53df212425dabb5572425da3b4234465ed494508725ddbba340425d73ae38a6fdec3aa2124240600c4f06fc0600c212425d73ae4f06fdd53aa3786ee49c9220e6e248c9036a6d1ce3d13646c647c8e35c425cfb9c35a41e46b9b1f26ae42c8408c119cb3963503e64138908c11a463961c238645ba53c678cfe9fd7152180600c0b01600600c906e280600c0b01600600c234465d1c8a22c455d0ba0340425ce39c20241dcf39b33e679c4b9d0da1b244c8821c3e5c33890ce11a43b9671521a42c840b0161c2384906e2a413890b016240b841e03bdd3ba6556aa954aa8726e280600c0f61e80600c1c2385d2ba53e47c553aa61c2385d2ba54f478cfe9fd714e280600c50e1600600c726e29c4b890f61e9c939151ca364047f514a25bfc7e714e29c4b8950e161c23842344663ec7c508725c738d340425c038038a6fe3db7f212425c03804f06fdbfb7f3786ee3d47920e6e23c47736a6d1bac763646c63ac7435c425bc37535a41e39b74234465be47222c455bd379340425bab7520241dbbb7401803238c700180310c21776f1bddb46e21a5bdbb3f68db1b235c6a2d65a9fac65018031d44320180310434376f17ddb45e21a5bdbb3f676eedddb3b62d65a9fabf4018031d43a80180310b2152165b527a75216dad27c020180313bb60018030b6c0d21a5bc8616e76f1bddb46e2d65a8b49688db1b235c6a212425dac69212425da468212425dabb521242633c662d65a9fac652ce598b2964212425d746437e6fdd545c21242631c6237e6fe30c6021a4348610c76f17ddb45e21a5bdbb3f6216d54853542d65a9fabf44b095da9964212425d745d37e6fdd545c212425d73ae37e6fe2dc5a21a435bb3762a4544a814f704e09c0c2021a435bb37601803217c2e01803104208212425ce45920e41dcdc582124262bc4c20e41e2b4551f23e61e43b08c11a15429714e29c4c490b0161c2454714e2a23c250b016229c5221242628c5037e6fdbfb7f212425ce44f20e41dcdc4e21242626c4c20e41e25c4a216dad27c02216da527b161f23e5c4c4908c119cb4481f23e623c2508c11a234452124262244320e41e214412ce5993a2554b0cb5964011f23e62043f08c11a1f43d714e29c4c2c0b0161c2427714e2a1e43b0b01621d4391fa57c7e15e704e09c0b81714e2a1c4370b01621b4352124261a43337e6fe07c0e0180308595201803085a58216da527b162169dd27a76216d5527c2d2169dd27a76018031d44320180310421b01803218c300180310c217705089c0c2121a5bdbb3f6704e09c0c202d65a9fabf401803217c2e0180310b21582b05209c1221a435bb3ed01803105a0a0180300600c21642d27a4f216da527b162169dd27a76216d5527c2d2a45452a2514b095d2b2551f23e5c4c2c08c119cb42b1f23e5c4b8908c11a15429714e29c4c280b0161c2427714e2a134250b0162124231fa57c7e15e705089c0c212ba570ad95a704e09c0c20212425c041f37e6fdbfc1e2124260ec1c37e6fe0dc1a714e2a0cc180b01620bc1629c534a614b82b05209c1221242608c1037e6fe07c0e01803085a580180308590b018030b6c0d018031b5b6a2165b48516c216dad27c022ce598b29644b0cb596401216da4853f82169dd27a7621642c8510a2a45452a251212425f8bf020e41dba37421a435bb3ed21642c8510a01803103a07018031b0c0c21642d27a621fa3f47e0fc01803085b2e01803085b2a0180318d40b0180319940a410fed9a3fa216cc927b317f2855a633465ccb59632b01803204c08018030c1182216cc127b2f18a31521a43654ca59432718ac8990b200180308590b01803085b184108219a34b21642d27a4f2a45452a25129c534a614b018031b5b6a0180308590b018031adc07018030c119501803203405018030c9191216c6927b1918a4ed21b15630c5d8b24f26e4d935b14018030c818f018031abb57018031adb5b018030c718d21642d27a4f24a49187243018030c618b01803202403216dad27c0221642d27a4f4b0cb59640121642d27a620180319cc00018031243ff018031ff34d018031febfc1fa3f47e0fc410fed9a3fa1fa3f47e0fc7f2855a63340180312fa5e01803199b3321a4348610c216da4853f80180319cbf7018031242720180319cb3901803137a471fa57c7e15e4108219a33401803137a470180319eb3c21a5bdbb3f62165b48516c2d65a9fabf42ce598b2964212425babf320e41dba3f2212425f8bf020e41df7bee21a435bb3ed2a4544a814f212425f63eb20e41df53e90180306a92a0180300600c4108219a3342a45452a2510180308590b018031b4b17018030bf17e018031abbe81fa3f47e0fc4108599a34c3e480560905556aa973aca570adc0600c2347340600c59ca340600c2344640600c2347340600c59ca340600c3f47e9e23c4572424e09c1570addf33e5234735e53c93f47e9e23e7212424e09c15487e9eabc4212424e09c1572425e1bc3570addf33e53c0780efaa23c678cf11e251ca340600c37e6fc0600c3ec7d4fa1f33c678cf12992344640600c5087240600c2244240600c38a6fc0600c35c4240600c20e41c0600c59ca35f23e3234465e03e251ca35f0be037e6fdd53df234735ef3dd59ca35ee3db20a425d9bb5594425d83b4234465ed3d9508725ddbba224425d63ae38a6fdec3aa35c4240600c2124240600c504a05ebbd651ca354628b4fc7e9eabc4594425ea1c1212425e1bd3212425e1bc335c425e93c3212425e1bc3572425dabb5570adde03bf212425dabb5340425da3b4212425ce3d120e41dcdb9b35c425cfb9c20e41dcdb9b76eedddb3b621a435bb376556aa973aca3c678c849ae5cc78ce690952e78d469092347340600c51ca340600c20a4240600c5944240600c5724240600c570adc0600c35c4240600c3404240600c4f478c849093bc7755bbd02124240600c3404240600c5ccf3ce6bce52ef3546bcc2124240600c2124240600c20a4100600c594ec40600c7967e9e23c4570add432853f47e9e23c4340424e09c1234735e53c951ca35e43c720a425e33c3594425e2bc33f47e9e23c4212424e09c1212425e1bc3212425e1bc3212425e1bc3340425e1bc32347340600c3947240600c20a4240600c38a6fc0600c3c2780efbc23bc774ee1db2124240600c37e6fc0600c35ceb40600c3806fc0600c572425dabc1570adde03bf35c425df3b5340425da3b4234735debbc394725ddbba20a425dcbae38a6fddc3aa21a4348610c76eedddb3b6212425dabb5212425da3b420a411d9bb2594ec5d83af212425d73ae37e6fdd53aa35ceb5d63ab3806fdd53a9018031d43a801803104208704e09c0b8121a435bb376018031022040180300600c4043bdd3ba63e4805001ff1d8385d2ba53bc78cff1fd726e280600c3a27400600c714e280600c0e61600600c1c2385d2ba53c678cfe9fd1c2385d2ba43c678cfe9fd714e280600c0b01600600c710e1c0600c0b01600600c234465d1ba222c455d0ba0224425cfb9c20241dcf39b1f23e5c4b9d08c119cb39621c3e5c338908c119cb396212425ce39c20e41dcdb9b20a411cd399202401cc3971f23e5c4b8908c119cb3961ec3d5c338507e0f9cab94726e29c4b893a2741c9391714e29c4b890e6161c2384234735c838f394725c738d20a425c638038a6fdc5b7f714e29c4b890b0161c2384710e1dc33850b0161c23831fa3f47e0fc704e09c0b81212425c038037e6fdbfb7f212425c03803806fdbfb7f6fcdf4770ed580bb976aec556aa954aa83e47c561112674ce8700e05d6afd752e9674ce8700e05d08e12ca593e4805001ff556aa973aca3bc78cff1fd5cc78ce69093c678cfe9fd5867c5611a03c678cfe9fd4f478c84909556aa973aca1be37cefaa23e47c5611121d63a8fa1f33d878d469091ca37d4c1df4708e11bad81be37c6f0de5ae8e15da371be37c6f0de3e4805609051d63a8fa1f33bc78d5b9091ca37cf69df580afd5f2bd1d63a8748e85788e15da371ca37c720de46c8d86d8e60180300600c5748d8710db0180300600c674ce8700e04708e12ca593c678cfe9fd3c678c849093c678c849091be37cef9df4708e11ba371be37c6f0de0180300600c4043bc770ed46c8d86d8db0180300600c0180300600c6fcdf4770ed01803104a1c01803104343018031aab5f0180313bb60216d54853542169dd27a764b095da99642a45452a2532a4544a814f4b095d2b25521642c8510a21642d27a4f234465be37b22c455bd379224425bc37520241dbbb7421a435bb37621642c8510a212425bab7520e41dba37420a411b9b72202401b8b700180306a8d50180300600c01803103a14018031b0b6101803109a12018031b7b6e2165b527a751fa57c7e15e2ce5993a2552ba570ad95a0180308595201803085967018031b4b170180313bb604108599a34c2169dd27a764108219a34b2a45452a25101803107a0e018031b6b6c2a45452a25329c534a614b018031b5b6a018031b4b17686d09a0b4021642d27a62018031adb68018030c1182018031b3b66018031b2b642165b527a7518a9b921a6d2ce5993a2554d84d935a6a1823045fa690c8190310622a45452a25119a33123245018030c017f018031abb570180308590b0180308590b4108219a33421642d27a4f01803103a07018031b1b6201803103a07018031b0b6121642d27a4f1fa3f47e0fc0180313bb60018031aab5f01803085b1701803085b5e670cdd9b3354b095d2b2554108219a33421694927a51018031adb5b018030c118221642d27a4f18a31521a43018030bf17e018031abb57018031aeb5c018030c3185018031adb5a018030c11812a45452a25319a3312324521694127a4e18a91121a42018030c017f018031acb58018030bf17d018031abb5621a5bc8616e216d54853542d65a8b49684b095da9964018030250500180319db520180302504a018031a8b502a45452a2532ce5993a2550180319cb4f01803124272018031a734d0180319fb3e1fa57c7e15e4108599a34c2ba570ad95a4108219a34b0180312434a01803199b49018031a424a018031a3b46018031a2b4401803125a4a29c534a614b686d09a0b400180319fb3e0180319eb3c0180302504a0180319db3b0180300600c674ce8700e00180319cb39018031242481fa3f47e0fc670cdd9b3351fa3f47e0fc4108219a3340180312424801803199b33462c1d8330518a314618c3216cc927b31216cc127b2f65ccb59632b654ca59432701803124b261702e12432501803139a491702e19232318ac8990b201823045f8bf47a8f51e31f3f47e91d23a47a8f58f31d3f47e98e31b21642d27a4f216c6927b1921642d27a4f630c5d8b24f01803138a701702e12424818a4ed21b151824e45f93826e4d935b142664c89893047a8f51e3133f47e91d31247a8f588a3c3f47e98830f21642d27a6221642d27a4f24a491872432443206392147a8f51e23c3f47e986a3a0c82cc590b14628c517a2f21242514b0c21242513a2721242585b0a21242584b081562a8548a8462c1d833052124258230321242581301212425802ff43e87d0f21e462bf917afd18a4ec6193a5f8bed7d22f26e4d89a9344628c517a2f24a490918c30c029c530a50180300600c01803124a491702e137a4721642d27a4f2a45452a2510c819031062462bf917afd0c8190310625f8bed7d22f21242510af943e87d0f2f82124257ba2143e87d7b2f521242510a2143e87d7a21e3f47e8fcaf30aa1542a0543f47e9792f10aa154568ac3f47e9782ef0aa154510a13ee7dc5009f0180300600c556aa954aa8546780efaa2542a814fa9e3b4a754e29b3e47c553aa63ec7d4fa1f34f478cfe9fd3dc7814c1df53478cf129952ca554a29352e78cf59e2522769481d93b0a484c8981242488f91f51e7604a08f124248de91f3e47c4f827b3d47a4f41e74f478cf11e23ae768f29d94f2760479e613c274d29a43c87604408f12e248d191f1202684c8980180308e11c12a2404a08f018030d111c3e4805001ff3ec7d4fa1f33bc78cff1fd3dc780f69df3e47c4f81ef3d47a4f41e73d878cf59e23ae768f29d93c678cfe9fd3c0780ef9df3c678cfe9fd3c2780ef9df3c678cf11e23b4768ec9d93bc774ee1db3ae758ea9d43b0760479e61242488f91f3c87604408f1242488f91f3b07604788f1242488f91f3a67484408711c2348f11d1202404788f0180308e11c114224440870180308e11b1e03bc770ed1d63a8748e81d8384700e01ca37c720de1c2384700e01be37c6f0de1ce3706d8e613c2744e09b1c6370710db12e2484b0911202684c8981042084308612a2404a08f104208498861b83706d8db124248488911ba3706d8db11c2344608b1202404788f104208430861142244408710620840880580bb976aec556aa954aa85cab900600c504b840600c3e47c561112556aa973aca59ca340600c2344640600c5d6afd752e93e4805001ff5d08e12ca593bc78cff1fd5bc8f40600c5bab700600c47a8f40600c5b27e80600c556aa973aca3e47c5611125cc78ce69093d878d469092347340600c59ca340600c20a4240600c5944240600c01803124a491b42e1242485cab9171ae2504b85702df5bc8f51e23c5bab716dada47a8f51e23c5b27e91d23a1be37cefaa24708e11ba3751ca340600c43e87c0600c1d63a8fa1f34708e11bad81ca37d4c1df5ae8e15da372344640600c58cac40600c2244240600c55a87c0600c5487e80600c0aa1540600c59ca356b2d52344655b2d451ca3569ad243e87d0f2d1234735682cf59ca3566acc20a42565a2959442564a27234465642c758cac5582af22442562a2155a87d6221e5867c5611a03e4805609054f478c849093bc78d5b9095724240600c570adc0600c2124240600c3404240600c1d63a8fa1f3580afd5f2bd1ca37cf69df5788e15da372347340600c564ac40600c20a4240600c55a87c0600c1d63a8748e846c8d86d8e61ca37c720de5748d8710db504a040600c0ee1d80600c4fc7e80600c0e41540600c57242514a29570add5b2b521242514a2934042513a272347355a2b3564ac5582af20a4255722155a87d5621e1e03bc770ed556aa954aa81b42e00600c0f61e80600c1c2384700e03e47c553aa61c2384700e04f478cfe9fd1702e00600c50e1600600c3f47e8fcaa50aa1542a0545487e93e9f90aa1542a054546780efaa2542a814fa9e51ca340600c514a240600c3b4a754e29b3b07604788f3786ec0600c20e6e00600c3ec7d4fa1f353478cf12993dc7814c1df52e78cf59e22344640600c5087240600c3404240600c38a6fc0600c52ca554a2933b0a484c898522769481d951e7604a08f36a6d00600c3646c40600c35c4240600c35a41c0600c1b42e00600c0f61e8e79ce51ca354628b514a24df2881702e00600c50e160e19c323446543285508724e41c7340424e09c138a6fd419be4f87dc0600c0180300600c504a054027f0ee1d83a8744fc7e93e9f90e4154388543ee7dc2086e0180300600c4f87dc340410180300600c3c0780ef9df3e47c4f827b3c0780ef9df4f478cf11e22124240600c4f06fc0600c3d47a4f41e74f2760479e63404240600c20241c0600c212424e09c14f06fcdf1be4628c517a2f18a314618c346a8d119a3219a330658ca4628c117a2e18a310618c20c01802f05e0180300600c0c017c2f05d0180300600c2169dd27a762165b527a752a45452a2512ce5993a25501803124a731702e12427201803138a701702e137a4718a9b921a6d1823045f8bf4d84d935a6a1823045fa6947a8f51e2683f47e91d26747a8f5332653f47e93226321642d27a622a45452a25101803130a601702e12fa5e47a8f52ea5c3f47e91fa3e2124252da5a21242513a270c8190310654628c517a2f4708e12ca593c678cfe9fd47a8f40600c3f47e80600c3c678c849093c678c849092124240600c2124240600c21642d27a4f21642d27a4f01803124a491702e12424818a31521a431823045f8bf47a8f51e23c3f47e91d23a4b095d2b2552a45452a25321694927a5121694127a4e01803126a4c1702e125a4a01803124a491702e12424719a33123245192320638c618a91121a421823005f8be47a8f520a403f47e91fa3e47a8f51e23b3f47e91d2391be37cef9df4708e11ba372124240600c43e87c0600c1be37c6f0de46c8d86d8db3f47e80600c0aa1540600c0c8190310624628c517a2f21242514a2921242513a2721242510a2143e87d0f21e0c81903106546a8d119a320c818c310614628c117a2e21242516a2c21242515a2a21242514a2821242513a2621242512a2443e87d11a2221242510a2043e87d0f21d01803104a1c0180310421b0180310d2190180310c21738480c2505021a5bc8616e3847082504a2d65a8b496801803104a090180310b21501803103a140180310320601803109a1201803108a102165b48516c1fa57c7e15e2ce598b29642ba570ad95a01803102204018030258521f63ec7d1590180306a8d501803107a0e01803106a0c2a4544a814f29c534a614b01803105a0a0180302584b294524a41470180306a92a01803104a09018031042083847082504a21a4348610c01803103a070180310320621642c8510a1fa3f47e0fc0180310220401803102851018031022040180302584b1f63ec7d0fa0180306a8d50180300600c38480c250504043bc770ed3e4805001ff1d8384700e03bc78cff1fd1b42e00600c3a27400600c1702e00600c0e61600600c3ee7dc0600c0180300600c1c2384700e03c678cfe9fd1702e00600c0b01600600c3f47e8fc9f90aa1542a0543f47e8fe1fb0aa1542d0593f47e8fc9f80aa1542a0533ee7dc208410180300600c3ee7dc208400180300600c3ec7d4fa1f33e47c4f81ef3dc780f69df3d878cf59e22347340600c3947240600c20a4240600c38a6fc0600c3d47a4f41e73b0760479e63ae768f29d93c87604408f2344640600c22c4540600c2244240600c20241c0600c3c0780ef9df3c678cf11e23c2780ef9df3bc774ee1db2124240600c37e6fc0600c2124240600c3806fc0600c3b4768ec9d93b07604788f3ae758ea9d43a6748440872124240600c20e41c0600c20a4100600c2024000600c1b42e00600c3a2740e79ce1702e00600c0e6160e19c3234734e61cb394724e41c720a424e31c138a6fce21be1702e00600c0b0160e19c30180300600c3847082504a212424e09c137e6fcdf1be212424e09c13806fcdf1be10a214420840740e81d83b0fe1f83e87c0740e41c037124248de91f1202404788f1f26ac0600c08c1180600c3503e40600c08c1180600c3786ecdd1b920e6e0db9b636a6d0841b33646c4d81af35c4248890835a41cd61061f26acd51a908c1187b8f73503e4d38f808c118d30f713c274d29a41202684c89812e248d191f12a2404a08f33e6780600c0da1b00600c21c3e40600c0ce1180600c018030d111c0180300600c03c0d80600c0180300600c0660780600c0180300600c2344648c1a122c4548a1133404248410820241c8810633e6787c10f0da1b0ce99c21c3e47a0f80ce118cd8f703c0d8cd199018030678cf066078cc0d2018030cb8cf018030c2196018030c1195018030ca193018030c91911a85086994118a4ec6193a2804fc9f0d326e4d89a934018030c818f018030be17c1824e45f9380c8190310622664c8989300c82cc590b1018030c2184018030c718d1a8350698d324a490918c3018030c618b018030c5189244320639211562a8548a80c029c530a509612c2504a018030c2184018030c11821a8350698d318a314618c3018030bf17e018030be17c1823045f8bf0c819031062018030c4187018030c3185018030c2183018030c11811b23606b8d619a330658ca1a8350698d318a310618c2018030c017f018030be17c018030bf17d018030be17b192320638c60c8190310651823005f8be0c818c310610c01802f05e09612c2504a018030b9973018030b89710921242384704c098120240180300600c018030bd1790180300600c018030bc1780c01802f05e0a41442804a0c017c2f05d09612c2504a018030bb976018030ba974018030b9972018030b897009e1382684c05a0b01582a0921202384704c0941202321a5bc8616e2165b48516c2d65a8b49682ce598b29642124248416320e41c831622124248410820e41cb09601fa57c7e15e1f63ec7d0fa2ba570ad95a1f63ec7d1591f23e47c15808c1187b9571f23e4ab15508c118aa15321a4348610c2a4544a814f29c534a614b294524a41471f23e4a314508c118a21430180306a8d51a8508699410180306a8d52804fc9f0d303c0789e93c018030678cf18a4ec6193a1824e45f93826e4d89a9342664c8989300180305c92f1702e05b92e018030968b91702e09612b0180306a92a1a8350698d303c078949280180309392624a490918c3244320639210180305c8b91702e0900b721c3e40600c08c1180600c1242488f91f1202404788f11c2348f11d114224440871f23e40600c08c1180600c1ec3d40600c07e0f80600c0180308e11c0180300600c0180308e11b0180300600c03c0780600c0180300600c03005c0600c0180300600c2344648c11722c4548a1132244248890820241c881061f23e47c10f08c1187b8f721c3e47a0f808c1187b8f721a4348610c21642c8510a2124248410820e41c8310620a410819022024007f8fe1fa3f47e0fc1f63ec7d0fa1f23e47c0f808c1187b8f71ec3d47a0f307e0f8790f10180300600c1e03bc770ed0180300600c1d8384700e00180300600c1b42e00600c1d63a8748e81ce3706d8e61ca37c720de1c6370710db0f61e80600c0ee1d80600c0e61600600c0e41540600c0180300600c1c2384700e00180300600c1702e00600c1be37c6f0de1b83706d8db1be37c6f0de1ba3706d8db0b01600600c0aa1540600c18a314618c31823045f8bf0180305c8b91b42e05b8b70180305c8b91702e05b8b70180306a8d51b23606b8d60180306a8d51a8350698d303c078690d2018030678cf03005c688d0018030678ce19a330658ca192320638c618a310618c21823005f8be0180305e8bc1702e05d8ba0180305c8b91702e05b8b6044088100200200400700e0180305a8b50180300600c0180305a8b40180300600c0440a4140270200400700e0440841001f02003c0700d0c82cc590b10c01802f05e0b01602b8b00aa1542a0540b0160578ae0aa154568ac1562a8548a80c029c530a50b0160520a30aa154510a10b01602b8570aa1542a0540841085009f08c118220440841082084108c1182204403c0781883103606c1782f13c2744e09b1202684c89812e2484b09112a2404a08f0e01bc0600c0da1b00600c0d21080600c0ce1180600c1042084988610a2144208403c0d80600c03606c0600c0660780600c03606c0600c124248488911202404788f11c2344608b114224440870841080600c08c1180600c0861080600c07e0f80600c1042084308610a21442084106208408800fe1f83e87c03c0780600c03606c0600c03005c0600c02804c0600c0c8190310620c01802f05e0f61e83c8780ee1d83a8740e61602b8570e41543885409612c2504a092124238470e01bc2086e0da1b03586a0d2108340410ce118330440c8190310650c01802f05e0c818c310610c017c2f05d0b01602e05b0aa1542d0590b01602b8560aa1542a0530a41442804a09e1382684c09612c2504a092120238470841082084108c118228440861082084007e0f81e83c0740e81d83b0180300600c0740e41c0370180300600c01602c0600c00600c0600c00e0180600c0060080600c0180300600c0180300600c04c098120240440881002003c0d81a83403606c1782f0660781903103606c1802f01602c1702e00600c0400805a0b01582a0440a41402704c094120230440841001f03c0780e81c03606c0d01903005c0b01502804c090110200400700e0180300600c02003c0700d0180300600c01602c0500900600c0400800e0180280400600800800⟩)
    (lowerCover 2 254 ⟨8, 0xbbbab9b8b69b9d9bb797afa09fb686aab5b49f9f9f9fb3b2a0b1b0afaeacadac6d6d6bab86aa9ba9a89f9fa7a6a4a3a2a192a572a09f9f9e659d9c9b999a62969698413a3a973a54963a9695949392819190988f8e8d417070888c8988878b8a8685414181807f84414183827d7e4170707b6d787c6d7a7374603a3a4170706e6d306f6c6b5a6a73727169683a673a66646563797877767560625a5958615f605e5d5b5c56573a5455535251504f4e4d4c4a494240413f3a3839373e3c3d3b3635344847464445433233312c2b302e2f2d292a284b27252624232122201d1b1c1a1513141219171816110f100e1f1e0d0b0c0a070506040908bc03010200⟩ ⟨11, 0x186f08e04bf57cef5ddfba972ae3dc3b756bad0598b175feb7562aa55129b527a3d45684cfe9e53a6734e39bd36a694cb9872e65549c92522e404708c5152244458830d214c2083b066063ff7e4fa1f23d77a8f29e43c5780eedda3b1754e8dce398724e35c337f6f0dd5b936a6c6d85ac35169cd299eb2e64ec7d8c30e602bf578ae35c0b71682c7580aed5c2ac542a7149a8e510a11412804f29c5362684c09692aa4f494921232414788d5172254408690820a406804fc9f63d87a4f29e43bc764ea1c93866e4d71aa34067cce197326644c61873065e4bc1742e05a4b095b2a653ca694c28e5089e1382664b4941252464808e91722a4488810b20e3fc7b8f11d038c6f0dc1b234c658c117e2f45d0b716a2cc590ae1582905009a1282384408610a1fc3f0790e81c43686c0d219c328610b81682b8540981242084007e0f41d8370640b41402704a0880f81d03405c088100160280480900e00c01000⟩ ⟨8, 0xa7a6755553333231302fa696755e5655534f333231300c75565554534f2316150c9c5e55533230259b64635e56544f0c9b7a64635e564f333231300cb3b2b19c9a635553333125b19b646356544f32300c55532556544f0cb2b19c565554534f25a7a69b7a7564635e55534f0cb3b2b19c9a63565554534f3331259b7a64635e564f0cb3b2b19c9a63565554533331259c9a6564635e55534f333125bb9b756564635e5654504f4e333231300cb39c9a65635f5e3332313004b3b2b19c9a7463565554534f33323130b1a7a69b7564635554534f32300c9c9a6564635e565554534f333125bba7a69b756564635e55534f3331307a564f333231302f0c9c5e56555453323025a7a69b7564635e5554534f0c9a6463565554534f333125a7a67555534f333231302f0c9c7a745e5655533230bbb363b2b19c333231302f9c5e32309c9a6564635e33319b64635e333130b19b646356543230a7a69c9a6564635e3331bba7a69b756564635e555333323130b39c9a7465635e55534f333231309b64635e56544f32300ca7a69a64633331a7a696755e555333323130b39c957465635e565554534f32301a18a7a69b75645e5554534f2919170cad956463565554534f3331251a159564635e565554534f251a18b72d1d2f2b1f1ba7a6947555534f291a1918170c75565554534f2f2316150c9c745e565554534f25ac7f4a8048270ebba7a69b756564635e55534f0cb3b29c9a7a74635e5655533331a7a69b7a7564635e555332300c967a5e564f333231300c79574826b39c9565635e55533230251a18a9a40e9b645e56544f2919170ca7a693916a807c4927267a74565553a67a755655530cbab96eb7939291906e6aa2807c4927260eaba47c7648260e7a564f0c5857494827265655545325a7a67555534f0ca4a2585748272674565554534f25bab56abcb667a7a67555534f2f0c9c7a745e565553b49fbbb3a77a756355530cb2b19c55534f258f8e6e803e3c27bb9b756564635e5654504f4e0cb3b2b19c9a71635553504e4c333125938f6e6c6b68359f9d6d6967665e369e6967665e3936b19b64634d4c323008059c9a6f6564635e504e33312504793c0a069b64635e4d4c333231300805b39c9a65635f5e56543332313004b76a356639362fa7a69b7564635e55545332309a646355534f333125ba939291906e6a93918f8e6b9f5e39755654504f4e333231302f0c9c715e5553504e4c32302592908f8e38b793918f8e8a896e37938d88866b939291908a378b8785389c5eac7fb5938f6e6c6a35b6b49f9d6d676636b49e6967399b64635eb3b2b19c9a6333318a6e6c6a383599665e3936b19b646332309a64633331aa81ab76817f7e7b4ba2807c7026a4807c76704826b593886e623735b69f986d675e3936349e69605e1c965e33323130b39c9565635e32301a18af8868383735ae98696736341ba9a49b645e5654291917a25827ada7a695646333311a15817f4a8070480e4a8a6e6c382d1d995e2b1f1ba8a2765848a7a694755553291a191817a858494827267a745655532819171615967a755e5655532316150ca85748269564635e55534f251a186e93916b939291906a92908f8e8f8eaaa5817e7baba47c76267058490e947a564f291a1918170c0e7e7d7b4ba27c260ea5817f5d5a4a47a4805c4845270e0da17b5d5a4b43a07c5c4941260d067d5946425654b7a276585748a7a67555535752484127267455534f93918a89378d8a898886218c888786858b87858a89888684878583785c49413c0d3e3c936e6c9f5e926e6c6b689e69675e767358514940270e755654504f4e2f0c7251403c260d9c715e5553504e4c258f6b6a68359d696766366a356639367052413c0a069b64635e4d4c08059a6f6463504e33312504817f80277e7b4b7c49267d4a480e398a6e6c38995e4d4c3332313008055f3230048868623837359869675e363487613735211e97603634201c965e799564635e1a18825d5a4b47435c4945410d5946425b44400643413e3c423f403d2e211e1d2c201f1c1b2d1d2b1f1b584927945654291a1918175748265553282519171615382f373536345241270e4f2316150c514026240d504e2f25223b3c3a211e14201c121d131f1b113c0a064d4c1a1808050d19170b0704100f060316150501020400⟩ ⟨8, 0x63f0c5f763f8b7ef0aa104ecc3f978d671fd6fe271e36fe257e5b4e471e36fe2048c048704df04dec3d778da71d96fc857c7b4e971fd6fe257e5b4e957c7b4e457fc6fd457fbb4b357eab4e971e86fc857c7b4e957c76ff163e7c5fac3f978da71d96fc857c76cee63f8c5f7c3f678da5756c554c3f478c163b8c5f5c3f478c157bdb4b371bd6fbe71b06faf57adb4f357f26ff157eab4e471e36fe257ad6cac63f0b7ef57eab4e971e86fc857c755ee579d55ee044b903a0a042b0446ed44a80aa12bec7adb78da04ab04c09f9e4a9957d96feb57eab4e971e86fc863e7b7e642419f9e57e5b4e44a99b2b171e36fe204e104e06564395f4847a7a6048804dd04dc048bcbca8685658284ba488da7a648a58f8e04df04dea7a648a5048c04dd04dc048ba7a648a5048804dd395fcbca5704c50404dc2b8b7adb78dac304780457d9c5d8c3d778d6cbca8685d0cf4a4957d56fd457d3b4d284ba65825704b40471046f0471ce6f6e576db4d1201fd0cf71ce6f6e57cdb4cc3938cbca6304c50471c96fc857c76c9c658284ba65b98483c304780463c6c5c4c3c27877767584bf65b984ba65b984836582605f26253baa7a5978c1046a04c084ba65b95704b40471046f0471566fbe57b5b4b384bf65b96304b70471b56fbe57bd6c5404bc0469b2b14aae04bb049a488da7a648a58f8e84ba65b95704b40471046f0463b8b7b657b5b4b3605f5e5d570455044a49b2b171b06faf4aae484757ad55ac04ab04699f9e4a99046604043baa6564a2041c048f8e488d46a944a8a7a648a53ea412a3a2a11ca042419f9e579d559c903a8685656484836582395f7675393874360404049b049a48478f8e4a994847469844970435040404680496488d4241049504948a89818004930452487f7c7b04510492041704910404903a8f8e488d048c048b42418a89048804876564605f5e5d5c5b5a25284c2625044b3b3a393837362827262524237372302f1e1d0404868565647a0478048483658271046f048180487f047e2b7d7c7b2e2d7a797877395f767557046c043938743663041a04201f737271706f6e576d6c6b046a046958174a49046804674847424104660418403f0435610404043b3a65642b041c0463621a1961130404605f5e5d570455045c5b5a25460444042b041c5904045817575655542221100f045304523433302f045104502e2d201f0404044f1e1d1817044e044d16150e0d284c26253e041204044b04040a0404044a494847464544434241403f3e3d123c04043b3a04042b04393837361c041a04043534330a320431302f2e2d042c2b2a042904040c0b06052827262514041204242322210a040804201f1e1d1c1b1a191817161514131211100f040403040104040404040e0d0c0b0a0908070605040403020100⟩)
    [[], [true]] (by
      unfold Machine.forward Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel) (by
      unfold Machine.backward Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (n): (Ex (Ey (Ez ((((2*n=x+y+z) & (TB[x]=@1)) & (TB[y]=@1)) & (TB[z]=@1)))))
def m9 := table 1 0x2ef ⟨4, 0x6664a66a66698676543210⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m9_spec : m9.Recognizes (fun v => (∃ x_x : Nat, (∃ x_y : Nat, (∃ x_z : Nat, ((((2 * v 0 = x_x + x_y + x_z) ∧ (wordTB.get (x_x) = 1)) ∧ (wordTB.get (x_y) = 1)) ∧ (wordTB.get (x_z) = 1)))))) :=
  m8_spec.projectSuffix m9
    (pairCover 2 323 ⟨8, 0xbbbab9b8b7b6b5b4b3b2b1b0afae7e47adacabaaa9a8a7a6a4a3a2a1a5a09f9895946073746c9e9d9c9b999a7779579796959493929190988f8e8d8c8988878b8a8685606273746c413f424081807f2b778483827d7e7b787c7a4e4d4b61464448472a4543464415517462706e6d6f6c6b6a5f737246447169686766646563797842405717777675194240413f48476062155a59580f615f605e3a5d5b5c392a155657175455531f1e22200602251123212220061f1e030252513331302e504f3331302e4e19174d4c18160d0b1d1b1c1a19171816274a262410bc494240413f3a3839373e3c3d3b36353448472a4644454315323331072cbc2b302e2f2dbc292a284b0c0a09080d0b0c0a09082725262411bc10bc2321222007bc06bc1d1b1c1a1513141219171816110f100e1f1e03bc02bcbc0d0b0c0a070506040908bc03010200⟩ ⟨4, 0x66666666666666aa666666666666666aaaaaaa6666668886666666666666666666688888888866666666666666666644444aaaaa66666666666666666666666644444a666aa66664446666aa66a6666a6666666aaaaa6666666666696a66aa66aa669998688666699886666aaaa666aa66aa66666669998866869966998866886677766776655776677665544554477667766554455443333221332233221101100⟩ ⟨9, 0x584f58b1b58464c501264145d3b8d4f5612e173b05ce931508c53631504c52431500c512584e98b3f8d4f56130314918b2f584658b1b8d4656130312798a9c1730c5d175027ccc655844d8b3e8d44d611831434c53631490c538314358b0c584f4c501314913b2f314053b2f1719ddab4260b8842e314f1490826414853b1742c5d1731404c52431490c524933399ed966b424cce310b98a2e172dc5cb71742c5ceb88c40ccf6331962310584e8c53931494c538333da2310314dcc536174d45d31553619ad0902a19ad09a4cd9ed9341a1dab4174c85d31173545cd566b424cce310b98a2e1735484d569b496130314058b2f8d465612e933399ed9954a4cc65314b4c52431490c52c31318c52b3a9d25529314a0c4c73149cc50e66b324cce580b98a2e31494c524314918b00341905cb73218d6ed73448c5ceb91484ccf65cae22310902a15462541a0c42e8fc7954d88e9a1602e8d0b9602e584718b1b8d46560d1572b45c2e551899ad067b3954d855189cad0198c96b0a69a8561181730c5d1731278c512553615462580b8c42e314498a9c5aad19acc29144da9548a411c8d173c85cf1224585cbc7d3e4bc5d224545ceb8a1c0cc6522111409f172ec5cba2e16c5c4f173c85cbc5bad8bc5d331956eb6552a54ea688c40ccf65bad96ed7310b8c42e5844cc49e31448c512310b93a2e3319623103143cc50e314353b0c5bb5cbc5d1742c5ceb81c08ccf6173c85cbc5bad8bc5d172ec5c2e5ac2954d8830b9442e3142549082d4145f078341545042f1760702314053b0076ad19ed97fbf954627ebf154d87d911602e22111dab422110842e551899ad067b399acc659445c2e170b96ab467b6554d8698b9602e551895462310b8c42e1730c5ceb5027ccc65223e85cb77d3e56ed77c3dd6eb6333d96eb6313d548f41713c5c2e2612c5cf3173c85cf15bb5cbc5d172dc5cb775ba96ed75bb5d6ed7173c05cda5bb5d00d4172105cef403508c45170b9409f331956eb61727c5cee170b9dab4170b8842e173b05cd52f175d6ea173545ce9173985c2e1c8e07a3c1739c5c7a379b8ee765d27cde6e1e8f05c2e4421d007f1713d1087170b85ce811889749f1739c5c7a379b8ee765d27cde6e173985c2e1c8e07a3c3b9d872381e8f04c2655361cad0552a54ea65aad154d8210b9442e72b4154a9310b93a2e528c8da6c198c85c675aad154d8210b9442e72b4154a9310b93a2e5aad1c8e3170b9c4e1170b9c0266fb78da95198c926926eb70a4516d9a03e2e36a5466324a0b85e2e369b066322d0b85e2e1719c4c26260b84c26341a16ab4341a0842e66b30a451510b83e2e172285cda65325007f172105c8323114ea74401fc8c45170b85c2e118885c2e67b6554d8698b9602e551895462310b8c42e5bb5d6ed71735884d5403508c4569b4960d166b419ece310b98a2e66b319651580b83e2e3a9d194c931320c4c7313198ac41730c4cc25027d82c0170b97ebe342f45cbc3218cbc5d172ec5cba2e16c5c4f5cae16eb6570b85c2e5aad166b2210b962263a9d04622582bc3e1e170b84c26572b44c26562ad54a9541a13a2e53a994a32310b9482e341a05c2e519a144a1170b9409f312793a9c48a41369a49a493298260b92e68472345c2e460b92c2e36a54d66a4a0b8d26849a492290260b91e2e47234944a460b9164a17228d0894421d0c85172105c8323114ea741713d0481170b8d068401fc8c45170b85c2e170b8947e11888fa7c221ec5c7a3c9e0ee763a9d0e672170b8944a389c0de6e221105c2e369b0d66a2d0b8d2681719c5c2e260b85c2e33194c86331184c05f2f174b85b2d1645e58170b8ae56170b8aa4a2a14ca451281103e2e1713c9c4d2612c94492411c8c452210c8441181005c2e1f8f87a3c1d8e87238180c05c2e1b8d84c26140a04c260904820101a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a85020100984822100783c080407034180b050241007030140804018080200⟩)
    (suffixCover 1 33 ⟨6, 0x8e28607dd71b69a69a6175d75555554d345040e38d2ca2060c0⟩ ⟨4, 0x1000020010925112049235184972a84⟩ ⟨11, 0x29650a9b52a23bc5786b055f93c472ad919ab055a4a853823f4187b8e79b23265dcab13822a3a45d88f0c011414000⟩ ⟨8, 0xaa9c9b908d8c88857f6c6b6a65635a595453473a383735342c15141312110e060501b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a67666359403f3c3b373534332e2c281613120f050401b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a676664635957403f3c3b373534312c292819161312050401b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a6766646359403f3c3b373534312c292817161312050401aa9c9b908d8c88857f6c6b6a65635a5953473a383735342c15141312110e0605aa9c9b908d8c88857f6c6b6a65635a595453473a383735342c151413120f0e060501aa9c9b908d8c88857f6c6a65635a595453473a383735342c1514120f0e060501aa9c9b908d8c88857f6c6b6a65635a595453473a383735342c2a15141312110e060501b1b0afa9a7a6a29f9b9491908a8685807f7a706e6d6b6a67666359423f3c3b3534322e2c2b281813120f0b040100b1b0afa9a7a6a29f9b9491908a868581807f7b7a706e6d6b6a67666359403f3c3b35342e2c2b281613120f05040100b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a67666359403f3c3b373534312e2c281613120f05040100b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a67666359403f3c3b373534332e2c281613120f0501b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a67666359403f3c3b3735342e2c2b281613120f050401b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a676664635957403f3c3b373534312c29281916131205040100b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a67666359403f3c3b373534332e2c281613120f05040100b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a676664635957403f3c3b373534312c2928191613120504b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a67666359403f3c3b373534332e2c281613120f05040100b1b0afa9a7a6a29f9b949291908a868581807f7b7a706e6d6b6a676664635957403f3c3b373534312c292819161312050401009b8d887f746a6563625a59585553443a3837352c2b141211100f050403009c9b8d8c887f746c6a6563625a595554533a383735342c1514120f0e0501009c9b8d887f6c6a65635a595554533a3837352c2b151412100f05040100aa9c9b908d8c88857f6c6a65635a5953473a383735342c151413120e0605009c9b8d887f6c6a6563625a5955533a3837352c2b151412100f050400aa9c9b908d8c88857f6c6a65635a595453473a383735342c1514120f0e06050100aa9c9b908d88857f7e6c6a65635a595453483a3837352c151412100f0501aa9c9b908d8c88857f6c6b6a65635a595453473a383735342c15141312110e06050100b0afa7a6a29f9b9491908a868581807f7c7a706e6d6b6a676663593f3c3b3534322e2c2b2813120f0b040100b1b0afa9a7a6a29f9b9491908a868581807f7b7a706e6d6b6a67666359403f3c3b3735342e2c281613120f050100b1b0afa9a7a6a29f9b9491908b8685807f7a706e6d6b6a67666359423f3d3c35342e2c2b281813120f040100b1b0afa9a7a6a29f9b949291908a8685807f7b7a79706e6d6b6a67666359423f3c3b373534332e2c281613120504009c9b8d8c887f65635a595855533a383735342c2b14110f05040300aba99e9b978d887f746a656362595553443a3837352c1412100f050100b2b0afaca7a29f9b908a868581807f7c7a706e6d6b6a676664593c3b34322d2c2b13120f0b040100⟩ ⟨6, 0x41e3202592597de49e49e41d38930930731c31b2473076993072476105c35d655351049349140f38d30b289207185103081⟩)
    [[]] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem query_spec : m9.Recognizes (fun v_ =>
    ∃ x : Nat, ∃ y : Nat, ∃ z : Nat, ((2 * v_ 0 = x + y + z ∧ wordTB.get (x) = 1) ∧ wordTB.get (y) = 1) ∧ wordTB.get (z) = 1) := by
  intro w
  walnut_query m9_spec w

end Examples.SumData.TB

-- Examples.Sumsets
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

#check Examples.Sumsets.atLeastAsManyZeros
#print axioms Examples.Sumsets.atLeastAsManyZeros

#check Examples.Sumsets.moreOnes
#print axioms Examples.Sumsets.moreOnes

#check Examples.Sumsets.oneDoesNotSuffice
#print axioms Examples.Sumsets.oneDoesNotSuffice

#check Examples.Sumsets.missed
#print axioms Examples.Sumsets.missed

#check Examples.Sumsets.unbounded
#print axioms Examples.Sumsets.unbounded

#check Examples.Sumsets.totallyBalanced
#print axioms Examples.Sumsets.totallyBalanced
