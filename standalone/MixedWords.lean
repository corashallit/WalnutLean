import Std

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

-- Examples.MixedWords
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

#check Examples.MixedWords.periodDoubling
#print axioms Examples.MixedWords.periodDoubling

#check Examples.MixedWords.balance
#print axioms Examples.MixedWords.balance

#check Examples.MixedWords.safe_rt2
#print axioms Examples.MixedWords.safe_rt2

#check Examples.MixedWords.safe_minrt2
#print axioms Examples.MixedWords.safe_minrt2
