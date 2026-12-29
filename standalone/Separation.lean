import Std

-- Two kinds of proof that a projection accepts every input.
-- Source relation: (y = 2^r or y = 2^(r+1)) and T[x] != T[x+y].
-- The prefix and suffix certificates use the same source and answer.
-- The main theorem is Examples.Separation.exact_sizes near the end.
-- https://github.com/corashallit/WalnutLean/blob/main/docs/Separation.md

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

-- Examples.ThueMorseDef
namespace Examples.ThueMorse

def thueMorse : Nat → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorse ((n + 1) / 2)
    else !thueMorse ((n + 1) / 2)

end Examples.ThueMorse

-- Examples.Direct
/-! Direct proof from the recursive definition in Lean's standard library. -/

namespace Examples.Direct

open Examples.ThueMorse

theorem even (x : Nat) : thueMorse (2*x) = thueMorse x := by
  cases x with
  | zero => rfl
  | succ x =>
    rw [show 2*(x+1) = (2*x+1)+1 by omega, thueMorse,
      if_pos (by omega), show (2*x+1+1)/2 = x+1 by omega]

theorem odd (x : Nat) : thueMorse (2*x+1) = !thueMorse x := by
  rw [thueMorse, if_neg (by omega), show (2*x+1)/2 = x by omega]

/-- No monochromatic three-term progression has step a power of two. -/
theorem shifts (r x : Nat) :
    thueMorse x ≠ thueMorse (x+2^r) ∨ thueMorse x ≠ thueMorse (x+2*2^r) := by
  induction r generalizing x with
  | zero =>
    obtain ⟨n, rfl | rfl⟩ : ∃ n, x = 2*n ∨ x = 2*n+1 := ⟨x/2, by omega⟩
    · left
      rw [Nat.pow_zero, even, odd]
      cases thueMorse n <;> decide
    · by_cases e : thueMorse (2*n+1) = thueMorse (2*n+1+1)
      · right
        rw [Nat.pow_zero, e, show 2*n+1+1 = 2*(n+1) by omega,
          show 2*n+1+2*1 = 2*(n+1)+1 by omega, even, odd]
        cases thueMorse (n+1) <;> decide
      · exact Or.inl e
  | succ r ih =>
    rw [Nat.pow_succ]
    obtain ⟨n, rfl | rfl⟩ : ∃ n, x = 2*n ∨ x = 2*n+1 := ⟨x/2, by omega⟩
    · rw [show 2*n+2^r*2 = 2*(n+2^r) by omega,
        show 2*n+2*(2^r*2) = 2*(n+2*2^r) by omega, even, even, even]
      exact ih n
    · rw [show 2*n+1+2^r*2 = 2*(n+2^r)+1 by omega,
        show 2*n+1+2*(2^r*2) = 2*(n+2*2^r)+1 by omega, odd, odd, odd]
      simpa using ih n

theorem shift26 (x : Nat) :
    ∃ y : Nat, (y = 67108864 ∨ y = 134217728) ∧ thueMorse x ≠ thueMorse (x+y) := by
  rcases shifts 26 x with h | h
  · exact ⟨_, .inl rfl, h⟩
  · exact ⟨_, .inr rfl, h⟩

end Examples.Direct

-- Examples.StateBound
/-!
# How large must a deterministic intermediate be?

P r x means that letters at x and x + 2^r differ. After a prefix for x,
appending zeros exposes P r x, P (r-1) x, …, P 0 x. There are Fibonacci
many possible answer strings. Thus even a *minimal* machine for this
one-variable predicate can be large.
-/

namespace Examples.StateBound

open Examples.ThueMorse Examples.Direct WalnutLean

def P (r x : Nat) := thueMorse x ≠ thueMorse (x + 2^r)

theorem even_step (r x : Nat) : P (r+1) (2*x) ↔ P r x := by
  unfold P
  rw [Nat.pow_succ, show 2*x+2^r*2 = 2*(x+2^r) by omega, even, even]

theorem odd_step (r x : Nat) : P (r+1) (2*x+1) ↔ P r x := by
  unfold P
  rw [Nat.pow_succ, show 2*x+1+2^r*2 = 2*(x+2^r)+1 by omega, odd, odd]
  simp

theorem yes (x : Nat) : P 0 (2*x) := by
  unfold P
  rw [Nat.pow_zero, even, odd]
  cases thueMorse x <;> decide

theorem no (x : Nat) : ¬ P 0 (4*x+1) := by
  unfold P
  rw [Nat.pow_zero, show 4*x+1 = 2*(2*x)+1 by omega,
    show 2*(2*x)+1+1 = 2*(2*x+1) by omega, even (2*x+1), odd, even, odd]
  exact fun h => h rfl

private theorem parity (n : Nat) : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega

theorem odd_zero (n : Nat) : P 0 (2*n+1) ↔ ¬ P 0 n := by
  unfold P
  rw [Nat.pow_zero, show 2*n+1+1 = 2*(n+1) by omega, odd, even]
  cases thueMorse n <;> cases thueMorse (n+1) <;> decide

theorem half (k x : Nat) : P (k+1) x ↔ P k (x/2) := by
  rcases parity x with e | e
  · exact (congrArg (P (k+1)) e).to_iff.trans (even_step _ _)
  · exact (congrArg (P (k+1)) e).to_iff.trans (odd_step _ _)

theorem after_no (x : Nat) (h : ¬ P 0 x) : P 1 x := by
  rw [half]
  rcases parity x with e | e
  · exact (h (e.symm ▸ yes (x/2))).elim
  · apply Classical.byContradiction
    intro hn
    exact h ((congrArg (P 0) e).to_iff.mpr ((odd_zero _).mpr hn))

private def counts : Nat → Nat × Nat
  | 0 => (1, 2)
  | n+1 => let t := counts n; (t.2, t.2 + t.1)

/-- F(n+2), with F(0) = 0 and F(1) = 1. -/
def count (n : Nat) := (counts n).1

theorem recurrence (n : Nat) : count (n+2) = count (n+1) + count n := rfl

/-- Representatives for histories of length n, newest observation first.
    The two branches prepend a yes, or a no followed by a yes. -/
def representative : Nat → Nat → Nat
  | 0, _ => 0
  | 1, i => i
  | n+2, i =>
    if i < count (n+1) then 2 * representative (n+1) i
    else 4 * representative n (i - count (n+1)) + 1

theorem two_steps (k x : Nat) : P (k+2) (4*x+1) ↔ P k x := by
  rw [show 4*x+1 = 2*(2*x)+1 by omega, odd_step, even_step]

theorem separate (n i j : Nat) (hi : i < count n) (hj : j < count n)
    (agree : ∀ k, k < n → (P k (representative n i) ↔ P k (representative n j))) :
    i = j := by
  match n with
  | 0 =>
    change i < 1 at hi
    change j < 1 at hj
    omega
  | 1 =>
    change i < 2 at hi
    change j < 2 at hj
    have e := agree 0 (by decide)
    have h0 : P 0 (representative 1 0) := yes 0
    have h1 : ¬ P 0 (representative 1 1) := no 0
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · exact (h1 (e.mp h0)).elim
    · exact (h1 (e.mpr h0)).elim
    · rfl
  | n+2 =>
    rw [recurrence] at hi hj
    by_cases h : i < count (n+1) <;> by_cases g : j < count (n+1) <;>
      simp only [representative, h, g, if_true, if_false] at agree
    · exact separate (n+1) i j h g fun k hk => by
        simpa only [even_step] using agree (k+1) (by omega)
    · exact (no _ ((agree 0 (by omega)).mp (yes _))).elim
    · exact (no _ ((agree 0 (by omega)).mpr (yes _))).elim
    · have e := separate n (i-count (n+1)) (j-count (n+1)) (by omega) (by omega)
        (fun k hk => by simpa only [two_steps] using agree (k+2) (by omega))
      omega
termination_by n

def zeros (w : Word 1) : Nat → Word 1
  | 0 => w
  | k+1 => zeros w k ++ [blank 1]

theorem observe (w : Word 1) (r k : Nat) :
    P (r+k) (values (zeros w k) 0) ↔ P r (values w 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [zeros, values_snoc, digit_blank, Nat.add_zero, ← Nat.add_assoc, even_step, ih]

variable {Q : Type} {A : Machine 1 Q}

private theorem same_run {u v : Word 1} (e : A.run u = A.run v) (k : Nat) :
    A.run (zeros u k) = A.run (zeros v k) := by
  induction k with
  | zero => exact e
  | succ k ih => rw [zeros, zeros, Machine.run_snoc, Machine.run_snoc, ih]

/-- Every deterministic recognizer, regardless of representation, reaches
    at least F(r+3) distinct states. No minimality algorithm is assumed. -/
theorem lower_bound (r : Nat) (h : A.Recognizes (fun v => P r (v 0))) :
    ∃ f : Fin (count (r+1)) → Q, (∀ i j, f i = f j → i = j) ∧
      ∀ i, ∃ w, A.run w = f i := by
  let name (i : Fin (count (r+1))) : Env 1 := fun _ => representative (r+1) i.val
  let word (i) := Classical.choose (exists_word (name i))
  have rep (i) : values (word i) = name i := Classical.choose_spec (exists_word (name i))
  refine ⟨fun i => A.run (word i), ?_, fun i => ⟨word i, rfl⟩⟩
  intro i j e
  apply Fin.ext
  apply separate (r+1) i.val j.val i.isLt j.isLt
  intro k hk
  have eq : A.accepts (zeros (word i) (r-k)) ↔ A.accepts (zeros (word j) (r-k)) := by
    rw [Machine.accepts, Machine.accepts, same_run (A := A) (u := word i) (v := word j) e]
  rw [h, h] at eq
  have aux (w : Word 1) : P r (values (zeros w (r-k)) 0) ↔ P k (values w 0) := by
    have e' := observe w k (r-k)
    rwa [show k+(r-k) = r by omega] at e'
  simp only [aux, rep] at eq
  exact eq

theorem million (h : A.Recognizes (fun v => P 28 (v 0))) :
    ∃ f : Fin 1346269 → Q, (∀ i j, f i = f j → i = j) ∧
      ∀ i, ∃ w, A.run w = f i := by
  have bound := lower_bound 28 h
  rwa [show count (28+1) = 1346269 by decide +kernel] at bound

end Examples.StateBound

-- Examples.Histories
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

-- Examples.PrefixBound
/-!
# A lower bound on the size of every prefix certificate

The source machine has two tracks, hidden y and visible x. The only
possible witnesses are y = 2^r and y = 2^(r+1). At an accepting state,
one more zero column tells us which witness was used. This observation
does not depend on the source machine's representation.
-/

namespace Examples.PrefixBound

open WalnutLean Examples.StateBound Examples.Histories

def Witness (r x y : Nat) : Prop :=
  (y = 2^r ∧ P r x) ∨ (y = 2^(r+1) ∧ P (r+1) x)

variable {r : Nat} {A : Machine 2 Nat} {g : Machine.Lower 1} {paths : List (List Bool)}

def Correct (r : Nat) (A : Machine 2 Nat) :=
  A.Recognizes (fun v => Witness r (v 1) (v 0))

private def idx (g : Machine.Lower 1) (w : Word 1) := w.foldl g.edge 0

private theorem snoc (w : Word 1) (a : Col 1) :
    idx g (w ++ [a]) = g.edge (idx g w) a := by simp [idx, List.foldl_append]

/-- The deterministic path through the certificate ends with at least one
    accepting source state. Every state in its label is supported. -/
private theorem reached (ok : A.backward (constant 1 true) g paths = true)
    (w : Word 1) : idx g w < g.size ∧
      (∀ q ∈ (g.label (idx g w)).2, A.Lifts w q) ∧
      ∃ q ∈ (g.label (idx g w)).2, A.accept q = true := by
  rw [Machine.backward, Bool.and_eq_true, decide_eq_true_eq, Cover.check,
      Bool.and_eq_true] at ok
  have inv : idx g w < g.size ∧ ∀ q ∈ (g.label (idx g w)).2, A.Lifts w q := by
    induction w using snocInduction with
    | nil =>
      change 0 < g.size ∧ ∀ q ∈ (g.label 0).2, A.Lifts [] q
      rw [ok.1]
      refine ⟨Nat.le_of_ble_eq_true ok.2.1, ?_⟩
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨Machine.hidden 1 p, p.length, by simp [Machine.hidden_drop], rfl⟩
    | snoc w a ih =>
      have step := allCols_spec (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ ih.1)).2 a
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at step
      rw [snoc]
      refine ⟨Nat.le_of_ble_eq_true step.1, ?_⟩
      intro q hq
      obtain ⟨s, hs, b, hb⟩ := Machine.successors_spec A a _ _ (step.2.2 q hq)
      obtain ⟨u, k, hu, he⟩ := ih.2 s hs
      exact ⟨u ++ [pushBit a b], k, by simp [hu], by rw [Machine.run_snoc, he, hb]⟩
  exact ⟨inv.1, inv.2, List.any_eq_true.mp
    (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ inv.1)).1⟩

private theorem identify (ha : Correct r A) {w : Word 1} {q : Nat}
    (support : A.Lifts w q) (accept : A.accept q = true) :
    (A.accept (A.step q (blank 2)) = true ∧ P r (values w 0)) ∨
    (A.accept (A.step q (blank 2)) ≠ true ∧ P (r+1) (values w 0)) := by
  obtain ⟨u, k, hu, e⟩ := support
  have hx : values u 1 = values w 0 := congrFun (values_extend hu) 1
  have hw : A.accepts u := by rwa [Machine.accepts, e]
  have hs : A.accept (A.step q (blank 2)) = true ↔
      Witness r (2*values u 1) (2*values u 0) := by
    have t := ha (u ++ [blank 2])
    simpa only [Machine.accepts, Machine.run_snoc, e, values_snoc, digit_blank,
                Nat.add_zero] using t
  rw [← hx]
  rcases (ha u).mp hw with ⟨hy, hp⟩ | ⟨hy, hp⟩
  · exact .inl ⟨hs.mpr (.inr ⟨by rw [hy, Nat.pow_succ]; omega,
      (even_step _ _).mpr hp⟩), hp⟩
  · refine .inr ⟨?_, hp⟩
    intro ht
    have h := Nat.two_pow_pos r
    rw [Nat.pow_succ] at hy
    rcases hs.mp ht with ⟨e, _⟩ | ⟨e, _⟩
    · omega
    · rw [Nat.pow_succ] at e
      omega

/-- Equal cover indices imply a common successful choice of distance. -/
private theorem common (ha : Correct r A) (ok : A.backward (constant 1 true) g paths = true)
    {u v : Word 1} (e : idx g u = idx g v) :
    (P r (values u 0) ∧ P r (values v 0)) ∨
    (P (r+1) (values u 0) ∧ P (r+1) (values v 0)) := by
  obtain ⟨_, lu, q, hq, h⟩ := reached ok u
  have lv := (reached ok v).2.1
  rw [← e] at lv
  rcases identify ha (lu q hq) h with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases identify ha (lv q hq) h with ⟨c, d⟩ | ⟨c, d⟩
  · exact .inl ⟨b, d⟩
  · exact (c a).elim
  · exact (a c).elim
  · exact .inr ⟨b, d⟩

private theorem compatible (ha : Correct r A)
    (ok : A.backward (constant 1 true) g paths = true) {u v : Word 1}
    (e : idx g u = idx g v) : Compatible (r+2) (values u 0) (values v 0) := by
  have z (k) : idx g (zeros u k) = idx g (zeros v k) := by
    induction k with
    | zero => exact e
    | succ k ih => rw [zeros, zeros, snoc, snoc, ih]
  intro i hi
  have step := common ha ok (z (r-i))
  have lo (w) : P r (values (zeros w (r-i)) 0) ↔ P i (values w 0) := by
    have a := observe w i (r-i)
    rwa [show i+(r-i) = r by omega] at a
  have up (w) : P (r+1) (values (zeros w (r-i)) 0) ↔ P (i+1) (values w 0) := by
    have a := observe w (i+1) (r-i)
    rwa [show i+1+(r-i) = r+1 by omega] at a
  rwa [lo, lo, up, up] at step

private theorem agree (ha : Correct r A) (ok : A.backward (constant 1 true) g paths = true)
    {u v : Word 1} (e : idx g u = idx g v) : P 0 (values u 0) ↔ P 0 (values v 0) := by
  have es : idx g (u ++ [1]) = idx g (v ++ [1]) := by rw [snoc, snoc, e]
  have c := compatible ha ok es 0 (by omega)
  rw [values_snoc, values_snoc, show digit (1 : Col 1) 0 = 1 by decide +kernel,
      odd_zero, odd_zero, odd_step, odd_step] at c
  exact c.elim (fun h => iff_of_false h.1 h.2) (fun h => iff_of_true h.1 h.2)

theorem le_of_fin_injection {m n : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  have nd : (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn]
    intro eq
    have e := congrArg Fin.val (inj _ _ eq)
    exact Nat.ne_of_lt lt e
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simpa using le

/-- For every correct source, every successful prefix proof of the universal
    projection must have at least M(r+3) nodes. -/
theorem lower (ha : Correct r A) (ok : A.backward (constant 1 true) g paths = true) :
    M (r+3) ≤ g.size := by
  let name (i : Fin (M (r+3))) : Env 1 := fun _ => pack (r+3) i.val / 2
  let word (i) := Classical.choose (exists_word (name i))
  have enc (i) : values (word i) = name i := Classical.choose_spec (exists_word (name i))
  apply le_of_fin_injection (fun i => ⟨idx g (word i), (reached ok (word i)).1⟩)
  intro i j h
  have e : idx g (word i) = idx g (word j) := congrArg Fin.val h
  apply Fin.ext
  apply inject (r+2) _ _ i.isLt j.isLt
  · have c := compatible ha ok e
    rw [enc, enc] at c
    exact c
  · have a := agree ha ok e
    rw [enc, enc] at a
    exact a

theorem at26 (ha : Correct 26 A) (ok : A.backward (constant 1 true) g paths = true) :
    3329 ≤ g.size := by
  have h := lower ha ok
  rwa [show M (26+3) = 3329 by decide +kernel] at h

end Examples.PrefixBound

-- Examples.TwoDistances
/-!
# A linear-size source for the two-distance projection

Before seeing a hidden 1 the machine stores whether P 0 holds (states 0
and 1). At the first hidden 1, that answer after the current visible bit
must be yes. Then we count trailing zeros. State 2+i means the hidden
value is 2^i and P i holds. State r+4 rejects forever.
-/

namespace Examples.TwoDistances

open WalnutLean Examples.StateBound Examples.PrefixBound

def phase (q d : Nat) : Nat := if d = 1 ∧ q = 0 then 1 else 0

def next (r q d b : Nat) : Nat :=
  if q < 2 then
    if b = 0 then phase q d else if phase q d = 0 then 2 else r+4
  else if b = 0 ∧ q < r+4 then q+1 else r+4

def source (r : Nat) : Machine 2 Nat where
  start := 0
  step q a := next r q (digit a 1) (digit a 0)
  accept q := q == r+2 || q == r+3

private def Inv (r x y q : Nat) : Prop :=
  q < r+5 ∧ (q < 2 ↔ y = 0) ∧ (y = 0 → (q = 0 ↔ P 0 x)) ∧
  ∀ i, i ≤ r+1 → (q = i+2 ↔ y = 2^i ∧ P i x)

private theorem lift (r x y q d b : Nat) (hd : d < 2) (hb : b < 2) (h : Inv r x y q) :
    Inv r (2*x+d) (2*y+b) (next r q d b) := by
  have small : phase q d < 2 := by unfold phase; split <;> omega
  have first (e : y = 0) : phase q d = 0 ↔ P 0 (2*x+d) := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact iff_of_true (by simp [phase]) (yes x)
    · simp [phase, odd_zero, h.2.2.1 e]
  have ht := h.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold next
    split <;> split <;> try split
    all_goals omega
  · unfold next
    split <;> split <;> try split
    all_goals omega
  · intro e
    rw [next, if_pos (by omega), if_pos (by omega)]
    exact first (by omega)
  · intro i hi
    cases i with
    | zero =>
      rw [Nat.pow_zero]
      by_cases hy : y = 0
      · rw [next, if_pos (ht.mpr hy)]
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · rw [if_pos rfl]
          exact iff_of_false (by omega) (fun h => by omega)
        · rw [if_neg (by decide), ← first hy]
          split <;> omega
      · rw [next, if_neg (mt ht.mp hy)]
        split <;> omega
    | succ i =>
      have step : P (i+1) (2*x+d) ↔ P i x := by
        rw [half, show (2*x+d)/2 = x by omega]
      have age := h.2.2.2 i (by omega)
      have now : next r q d b = (i+1)+2 ↔ q = i+2 ∧ b = 0 := by
        unfold next
        split <;> split <;> try split
        all_goals omega
      have eq : 2*y+b = 2^i*2 ↔ y = 2^i ∧ b = 0 := by omega
      rw [now, age, step, Nat.pow_succ, eq]
      exact ⟨fun ⟨⟨u, v⟩, z⟩ => ⟨⟨u, z⟩, v⟩, fun ⟨⟨u, z⟩, v⟩ => ⟨⟨u, v⟩, z⟩⟩

private theorem invariant (r : Nat) (w : Word 2) :
    Inv r (values w 1) (values w 0) ((source r).run w) := by
  induction w using snocInduction with
  | nil =>
    change Inv r 0 0 0
    refine ⟨by omega, iff_of_true (by decide) rfl,
      fun _ => iff_of_true rfl (yes 0), ?_⟩
    intro i _
    have := Nat.two_pow_pos i
    omega
  | snoc w a ih =>
    rw [Machine.run_snoc, values_snoc, values_snoc]
    exact lift _ _ _ _ _ _ (digit_lt _ _) (digit_lt _ _) ih

theorem small (r : Nat) (w : Word 2) : (source r).run w < r+5 := (invariant r w).1

theorem correct (r : Nat) : Correct r (source r) := by
  intro w
  have ages := (invariant r w).2.2.2
  change (((source r).run w == r+2 || (source r).run w == r+3) = true) ↔ _
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, ages r (by omega), ages (r+1) (by omega)]
  rfl

end Examples.TwoDistances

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

-- WalnutLean.Symbolic
/-!
# Prove that a whole family of certificates passes the Boolean checker

Generated proofs can reduce a concrete check by computation. When the
graph size is a variable, use these introduction rules to prove the same
local conditions symbolically.
-/

namespace WalnutLean

variable {n : Nat} {S : Type}

theorem Cover.check_intro {g : Cover n S} {ok : S → Bool} {step : S → Col n → S → Bool}
    (size : 0 < g.size)
    (good : ∀ i, i < g.size → ok (g.label i) = true)
    (closed : ∀ i, i < g.size → ∀ a,
      g.edge i a < g.size ∧ step (g.label i) a (g.label (g.edge i a)) = true) :
    g.check ok step = true := by
  rw [Cover.check, Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le size, every_intro ?_⟩
  intro i hi
  rw [Bool.and_eq_true, allCols]
  refine ⟨good i hi, every_intro ?_⟩
  intro j _
  have h := closed i hi ⟨j % 2^n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq_true_of_le h.1, h.2⟩

private theorem hit {A : Machine (n+1) Nat} {a : Col n} {qs : List Nat} {q : Nat}
    {b : Bool} (h : q ∈ qs) :
    (A.successors a qs).testBit (A.step q (pushBit a b)) = true := by
  induction qs with
  | nil => simp at h
  | cons t ts ih =>
    rw [Machine.successors, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · left
      cases b <;> simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    · exact .inr (ih h)

theorem Machine.backward_intro {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Lower n} {paths : List (List Bool)}
    (size : 0 < g.size)
    (root : g.label 0 = (B.start, paths.map fun p => A.run (hidden n p)))
    (good : ∀ i, i < g.size → B.accept (g.label i).1 = true →
      ∃ q ∈ (g.label i).2, A.accept q = true)
    (closed : ∀ i, i < g.size → ∀ a,
      g.edge i a < g.size ∧
      B.step (g.label i).1 a = (g.label (g.edge i a)).1 ∧
      ∀ q ∈ (g.label (g.edge i a)).2, ∃ t ∈ (g.label i).2, ∃ b,
        A.step t (pushBit a b) = q) :
    A.backward B g paths = true := by
  rw [Machine.backward, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨root, Cover.check_intro size ?_ ?_⟩
  · intro i hi
    rw [Bool.or_eq_true, List.any_eq_true]
    cases e : B.accept (g.label i).1 with
    | false => exact .inl rfl
    | true => exact .inr (good i hi e)
  · intro i hi a
    obtain ⟨lt, e, step⟩ := closed i hi a
    refine ⟨lt, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr e, List.all_eq_true.mpr ?_⟩⟩
    intro q hq
    obtain ⟨t, ht, b, rfl⟩ := step q hq
    exact hit ht

theorem Machine.suffix_intro {A : Machine (n+1) Nat} {B : Machine n Nat}
    {g : Suffix n} {paths : List (List Bool)}
    (size : 0 < g.size)
    (emptyBad : ∀ q ∈ (g.label 0).1, B.accept q = false)
    (emptyGood : ∀ q ∈ (g.label 0).2, A.accept q = true)
    (good : ∀ i, i < g.size → B.start ∈ (g.label i).1 ∨
      ∃ p ∈ paths, A.run (hidden n p) ∈ (g.label i).2)
    (closed : ∀ i, i < g.size → ∀ a,
      g.edge i a < g.size ∧
      (∀ q ∈ (g.label (g.edge i a)).1, B.step q a ∈ (g.label i).1) ∧
      ∀ q ∈ (g.label (g.edge i a)).2, ∃ b, A.step q (pushBit a b) ∈ (g.label i).2) :
    A.suffix B g paths = true := by
  rw [Machine.suffix, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.all_eq_true]
  refine ⟨⟨fun q h => (Bool.not_eq_true' _).mpr (emptyBad q h), emptyGood⟩,
    Cover.check_intro size ?_ ?_⟩
  · intro i hi
    simpa only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] using good i hi
  · intro i hi a
    obtain ⟨lt, h, e⟩ := closed i hi a
    refine ⟨lt, Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun q hq =>
      Machine.stateBits_spec.mpr (h q hq)), List.all_eq_true.mpr ?_⟩⟩
    intro q hq
    obtain ⟨b, hb⟩ := e q hq
    apply Bool.or_eq_true_iff.mpr
    cases b with
    | false => exact .inl (Machine.stateBits_spec.mpr hb)
    | true => exact .inr (Machine.stateBits_spec.mpr hb)

end WalnutLean

-- Examples.SuffixBound
/-!
# A suffix certificate of r+3 nodes for the very same relation

Start with the two accepting ages. Subtract one at each step until the
pair is [0,1]. Each node needs only two source states, independent of r.
-/

namespace Examples.SuffixBound

open WalnutLean Examples.TwoDistances

def graph (r : Nat) : Machine.Suffix 1 where
  size := r+3
  label i := ([], [r+2-i, r+2-i+1])
  edge i _ := min (i+1) (r+2)

def path : Nat → List Bool
  | 0 => [true]
  | i+1 => path i ++ [false]

def paths (r : Nat) := [] :: (List.range (r+1)).map path

theorem step (r q : Nat) (a : Col 1) (b : Bool) :
    (source r).step q (pushBit a b) = next r q (digit a 0) b.toNat := by
  change next r q (digit (pushBit a b) (0 : Fin 1).succ) (digit (pushBit a b) 0) = _
  rw [digit_succ, drop_push, digit_push_zero]

theorem reach (r i : Nat) (hi : i ≤ r+1) :
    (source r).run (Machine.hidden 1 (path i)) = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : Machine.hidden 1 (path (i+1)) =
        Machine.hidden 1 (path i) ++ [pushBit (blank 1) false] := by simp [path, Machine.hidden]
    rw [e, Machine.run_snoc, ih (by omega), step, next, if_neg (by omega),
        if_pos (by simp; omega)]

private theorem support (r i : Nat) (hi : i < r+3) :
    ∃ p ∈ paths r, (source r).run (Machine.hidden 1 p) ∈ ((graph r).label i).2 := by
  by_cases last : i = r+2
  · refine ⟨[], List.mem_cons.mpr (.inl rfl), ?_⟩
    change 0 ∈ [r+2-i, r+2-i+1]
    simp [last]
  · have h : r-i ≤ r+1 := by omega
    refine ⟨path (r-i), List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨r-i, List.mem_range.mpr (by omega), rfl⟩)), ?_⟩
    rw [reach r _ h]
    simp only [graph, List.mem_cons, List.not_mem_nil]
    omega

private theorem predecessor (r i : Nat) (hi : i < r+3) (a : Col 1) (q : Nat)
    (hq : q ∈ ((graph r).label ((graph r).edge i a)).2) :
    ∃ b, (source r).step q (pushBit a b) ∈ ((graph r).label i).2 := by
  simp only [graph, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [graph, step, List.mem_cons, List.not_mem_nil, or_false]
  have small : phase q (digit a 0) < 2 := by unfold phase; split <;> omega
  by_cases low : q < 2
  · by_cases last : i = r+2
    · refine ⟨false, ?_⟩
      rw [next, if_pos low, if_pos (by decide)]
      omega
    · by_cases h : phase q (digit a 0) = 0
      · refine ⟨true, ?_⟩
        rw [next, if_pos low, if_neg (by decide), if_pos h]
        omega
      · have z : q = 0 := by unfold phase at h; split at h <;> omega
        refine ⟨false, ?_⟩
        rw [next, if_pos low, if_pos (by decide)]
        omega
  · refine ⟨false, ?_⟩
    rw [next, if_neg low, if_pos ⟨rfl, by omega⟩]
    omega

/-- This is the executable condition used in the generated Lean files. -/
theorem upper (r : Nat) :
    (source r).suffix (constant 1 true) (graph r) (paths r) = true := by
  apply Machine.suffix_intro
  · change 0 < r+3
    omega
  · simp [graph]
  · simp [graph, source]
  · exact fun i hi => .inr (support r i hi)
  · intro i hi a
    refine ⟨?_, ?_, predecessor r i hi a⟩
    · change min (i+1) (r+2) < r+3
      omega
    · simp [graph]

end Examples.SuffixBound

-- Examples.SuffixMinimum
/-!
# Why fewer than r+3 suffix nodes cannot work

Read r zeroes and a one from the right. Up through that last one, the
certificate must supply a nonzero hidden prefix. Any repeated node on
that path (including one extra step) could be pumped. That would force
the same nonzero hidden prefix to work for arbitrarily long suffixes,
although every possible witness is at most 2^(r+1).
-/

namespace Examples.SuffixMinimum

open WalnutLean Examples.StateBound Examples.PrefixBound

variable {r : Nat} {A : Machine 2 Nat} {g : Machine.Suffix 1} {ps : List (List Bool)}

private def index (g : Machine.Suffix 1) (w : Word 1) := w.reverse.foldl g.edge 0

private theorem cons (a : Col 1) (w : Word 1) :
    index g (a :: w) = g.edge (index g w) a := by simp [index, List.foldl_append]

private def Live (A : Machine 2 Nat) (w : Word 1) (q : Nat) :=
  ∃ u : Word 2, u.map dropBit = w ∧ A.accept (u.foldl A.step q) = true

private theorem reached (ok : A.suffix (constant 1 true) g ps = true) (w : Word 1) :
    index g w < g.size ∧
    (∀ q ∈ (g.label (index g w)).2, Live A w q) ∧
    ∃ p ∈ ps, A.run (Machine.hidden 1 p) ∈ (g.label (index g w)).2 := by
  rw [Machine.suffix, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.all_eq_true, Cover.check, Bool.and_eq_true] at ok
  have inv : index g w < g.size ∧
      (∀ q ∈ (g.label (index g w)).1, False) ∧
      (∀ q ∈ (g.label (index g w)).2, Live A w q) := by
    induction w with
    | nil =>
      exact ⟨Nat.le_of_ble_eq_true ok.2.1,
        fun q hq => Bool.false_ne_true (ok.1.1 q hq),
        fun q hq => ⟨[], rfl, ok.1.2 q hq⟩⟩
    | cons a w ih =>
      have step := allCols_spec (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ ih.1)).2 a
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at step
      rw [cons]
      refine ⟨Nat.le_of_ble_eq_true step.1,
        fun q hq => ih.2.1 _ (Machine.stateBits_spec.mp (step.2.1 q hq)), ?_⟩
      intro q hq
      have h : ∃ b, A.step q (pushBit a b) ∈ (g.label (index g w)).2 := by
        rcases Bool.or_eq_true_iff.mp (step.2.2 q hq) with e | e
        · exact ⟨false, Machine.stateBits_spec.mp e⟩
        · exact ⟨true, Machine.stateBits_spec.mp e⟩
      obtain ⟨b, hb⟩ := h
      obtain ⟨u, hu, he⟩ := ih.2.2 _ hb
      exact ⟨pushBit a b :: u, by simp [hu], he⟩
  refine ⟨inv.1, inv.2.2, ?_⟩
  have h := (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ inv.1)).1
  rw [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with bad | ⟨p, hp, q⟩
  · exact (inv.2.1 _ bad).elim
  · exact ⟨p, hp, List.contains_iff_mem.mp q⟩

/-- A nonzero prefix forces the full number to have more digits than u. -/
private theorem threshold (v u : Word 2) :
    values (v ++ u) 0 < 2^u.length ↔ values v 0 = 0 := by
  induction u using snocInduction with
  | nil => simp
  | snoc u a ih =>
    rw [← List.append_assoc, values_snoc, List.length_append, List.length_singleton,
      Nat.pow_succ]
    have := digit_lt a 0
    omega

private theorem witness (ha : Correct r A) {w : Word 1} {p : List Bool}
    (h : Live A w (A.run (Machine.hidden 1 p))) :
    ∃ y, Witness r (values w 0) y ∧
      (y < 2^w.length ↔ values (Machine.hidden 1 p) 0 = 0) := by
  obtain ⟨u, hu, he⟩ := h
  let v := Machine.hidden 1 p
  have hv : A.accepts (v ++ u) := by
    rw [Machine.accepts, Machine.run, List.foldl_append]
    exact he
  have map : (v ++ u).map dropBit = List.replicate p.length (blank 1) ++ w := by
    simp [v, Machine.hidden_drop, hu]
  have hx : values (v ++ u) 1 = values w 0 := congrFun (values_extend map) 1
  have t := (ha _).mp hv
  change Witness r _ _ at t
  rw [hx] at t
  exact ⟨_, t, by rw [← hu, List.length_map]; exact threshold _ _⟩

private theorem pump {w z : Word 1} (pos : 0 < z.length) (eq : index g (z ++ w) = index g w)
    (k : Nat) : ∃ v, k ≤ v.length ∧ index g v = index g w := by
  induction k with
  | zero => exact ⟨w, Nat.zero_le _, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, ev⟩ := ih
    refine ⟨z ++ v, by rw [List.length_append]; omega, ?_⟩
    unfold index at *
    simpa only [List.reverse_append, List.foldl_append, ev] using eq

private theorem no_loop (ha : Correct r A) (ok : A.suffix (constant 1 true) g ps = true)
    {w z : Word 1} (forced : ∀ y, Witness r (values w 0) y → 2^w.length ≤ y)
    (pos : 0 < z.length) : index g (z ++ w) ≠ index g w := by
  intro e
  obtain ⟨p, _, hp⟩ := (reached ok w).2.2
  obtain ⟨y, hy, ey⟩ := witness ha ((reached ok w).2.1 _ hp)
  obtain ⟨v, hv, ev⟩ := pump pos e (r+2)
  have long := (reached ok v).2.1
  rw [ev] at long
  obtain ⟨t, ht, et⟩ := witness ha (long _ hp)
  have upper : t < 2^v.length := by
    rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.not_lt.mpr (forced _ hy) (ey.mpr (et.mp upper))

private def trial (r : Nat) : Nat → Word 1
  | 0 => []
  | i+1 => (if i = r then 1 else blank 1) :: trial r i

private theorem len (r i : Nat) : (trial r i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [trial, ih]

private theorem chain (r i j : Nat) (h : i < j) :
    ∃ z, 0 < z.length ∧ trial r j = z ++ trial r i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [trial]
    by_cases e : i = j
    · subst i
      exact ⟨[_], by simp, rfl⟩
    · obtain ⟨z, hz, ez⟩ := ih (by omega)
      rw [ez]
      exact ⟨_ :: z, by simp, rfl⟩

private theorem special (r : Nat) : ¬ P r (values (trial r (r+1)) 0) := by
  have pre (k : Nat) (hk : k ≤ r) : trial r k = List.replicate k (blank 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [trial, if_neg (by omega), ih (by omega), List.replicate_succ]
  have z (k : Nat) : zeros [1] k = [1] ++ List.replicate k (blank 1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [zeros, ih, List.replicate_succ', List.append_assoc]
  have obs := observe [1] 0 r
  rw [Nat.zero_add, z] at obs
  rw [trial, if_pos rfl, pre r (by omega)]
  exact mt obs.mp (no 0)

private theorem distinct (ha : Correct r A) (ok : A.suffix (constant 1 true) g ps = true)
    (i j : Nat) (h : i < j) (hj : j < r+3) : index g (trial r j) ≠ index g (trial r i) := by
  obtain ⟨z, hz, e⟩ := chain r i j h
  rw [e]
  refine no_loop ha ok ?_ hz
  intro y hy
  rw [len]
  rcases hy with ⟨rfl, hp⟩ | ⟨rfl, _⟩
  · by_cases hi : i = r+1
    · exact (special r (hi ▸ hp)).elim
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every suffix certificate for the universal projection needs r+3 nodes. -/
theorem lower (ha : Correct r A) (ok : A.suffix (constant 1 true) g ps = true) :
    r+3 ≤ g.size := by
  apply le_of_fin_injection (fun i => ⟨index g (trial r i.val), (reached ok _).1⟩)
  intro i j eq
  have e : index g (trial r i.val) = index g (trial r j.val) := congrArg Fin.val eq
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (distinct ha ok _ _ h j.isLt e.symm).elim
  · exact h
  · exact (distinct ha ok _ _ h i.isLt e).elim

end Examples.SuffixMinimum

-- Examples.PrefixOptimal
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

-- Examples.Separation
/-!
# Exact certificate sizes for the two-distance projection

The source and the one-state answer are identical in both comparisons.
The forward proof also stays the same. We count nodes of the certificate
for the other inclusion. This is a statement about these two checkers,
not a lower bound on the size of an arbitrary Lean proof.
-/

namespace Examples.Separation

open WalnutLean Examples.TwoDistances Examples.PrefixBound
open Examples.Histories (M)

def PrefixSize (A : Machine 2 Nat) (size : Nat) : Prop :=
  ∃ g : Machine.Lower 1, ∃ ps, g.size = size ∧ A.backward (constant 1 true) g ps = true

def SuffixSize (A : Machine 2 Nat) (size : Nat) : Prop :=
  ∃ g : Machine.Suffix 1, ∃ ps, g.size = size ∧ A.suffix (constant 1 true) g ps = true

def Minimum (P : Nat → Prop) (n : Nat) : Prop := P n ∧ ∀ m, P m → n ≤ m

/-- Exact node counts for the two directions of reading. -/
theorem exact_sizes (r : Nat) :
    Correct r (source r) ∧
    Minimum (PrefixSize (source r)) (M (r+3)) ∧
    Minimum (SuffixSize (source r)) (r+3) := by
  refine ⟨correct r,
    ⟨⟨_, _, rfl, PrefixOptimal.upper r⟩, ?_⟩,
    ⟨⟨_, _, rfl, SuffixBound.upper r⟩, ?_⟩⟩
  · rintro _ ⟨g, ps, rfl, ok⟩
    exact PrefixBound.lower (correct r) ok
  · rintro _ ⟨g, ps, rfl, ok⟩
    exact SuffixMinimum.lower (correct r) ok

theorem at26 : Minimum (PrefixSize (source 26)) 3329 ∧
    Minimum (SuffixSize (source 26)) 29 := by
  have h := (exact_sizes 26).2
  rwa [show M (26+3) = 3329 by decide +kernel] at h

theorem at48 : Minimum (PrefixSize (source 48)) 1618192 ∧
    Minimum (SuffixSize (source 48)) 51 := by
  have h := (exact_sizes 48).2
  rwa [show M (48+3) = 1618192 by decide +kernel] at h

theorem at100 : Minimum (PrefixSize (source 100)) 3626169232672 ∧
    Minimum (SuffixSize (source 100)) 103 := by
  have h := (exact_sizes 100).2
  rwa [show M (100+3) = 3626169232672 by decide +kernel] at h

theorem exponential (k : Nat) {m : Nat} (h : PrefixSize (source (3*k)) m) : 2^(k+1) ≤ m :=
  Nat.le_trans (Histories.exponential (k+1)) ((exact_sizes (3*k)).2.1.2 _ h)

def forward (r : Nat) : Cover 2 (Nat × Nat) :=
  ⟨r+5, fun i => (i, 0), (source r).step⟩

theorem forward_ok (r : Nat) : (source r).forward (constant 1 true) (forward r) = true := by
  rw [Machine.forward, Machine.compare, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨rfl, rfl, Cover.check_intro (by change 0 < r+5; omega) ?_ ?_⟩
  · intro i _
    simp [constant, Machine.pre]
  · intro i hi a
    refine ⟨?_, beq_iff_eq.mpr rfl⟩
    change (source r).step i a < r+5
    have small : phase i (digit a 1) < 2 := by unfold phase; split <;> omega
    change i < r+5 at hi
    simp only [source, next]
    split <;> split <;> try split
    all_goals omega

/-- Both finite proof rules yield the same theorem about all natural numbers. -/
theorem via_prefix (r x : Nat) : ∃ y, Witness r x y := by
  have h := Machine.Recognizes.project (correct r) (constant 1 true)
    (forward r) (PrefixOptimal.graph r) (PrefixOptimal.paths r)
    (forward_ok r) (PrefixOptimal.upper r)
  exact ofTrue h (fun _ => x)

theorem via_suffix (r x : Nat) : ∃ y, Witness r x y := by
  have h := Machine.Recognizes.projectSuffix (correct r) (constant 1 true)
    (forward r) (SuffixBound.graph r) (SuffixBound.paths r)
    (forward_ok r) (SuffixBound.upper r)
  exact ofTrue h (fun _ => x)

/-- Unshared encoding cost of padding witnesses, separate from node counts. -/
theorem padding (r : Nat) :
    2 * ((SuffixBound.paths r).map List.length).sum = (r+1)*(r+2) := by
  have len (i : Nat) : (SuffixBound.path i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [SuffixBound.path, ih]
  have aux (n : Nat) : 2 * (((List.range n).map SuffixBound.path).map List.length).sum =
      n*(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
          List.map_singleton, List.map_singleton, List.sum_singleton, len,
          Nat.succ_mul n (n+1+1), Nat.mul_succ n (n+1)]
      omega
  simp only [SuffixBound.paths, List.map_cons, List.sum_cons, List.length_nil, Nat.zero_add]
  exact aux (r+1)

end Examples.Separation

#check Examples.Separation.exact_sizes
#print axioms Examples.Separation.exact_sizes

#check Examples.Separation.exponential
#print axioms Examples.Separation.exponential

#check Examples.Separation.at100
#print axioms Examples.Separation.at100

#check Examples.Separation.via_prefix
#print axioms Examples.Separation.via_prefix

#check Examples.Separation.via_suffix
#print axioms Examples.Separation.via_suffix
