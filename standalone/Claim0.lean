import Std

-- From §3.5 of Cora and Jeffrey Shallit, https://arxiv.org/abs/2612.10148
-- def claim0 "Ei,n n>=1 & Au (u>=i & u<i+n) => H8[u]=H8[u+n]":
--
-- Run Lean on this file to check the proof and print its statement and axioms.
-- Generated with https://github.com/corashallit/WalnutLean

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


-- Examples.Claim0
-- Generated by WalnutLean. The proof obligations are checked by the Lean kernel.
-- Query: Ei,n n>=1 & Au (u>=i & u<i+n) => H8[u]=H8[u+n]
namespace Examples.Claim0
open WalnutLean


def wordH8 : Binary where
  start := 0
  step q b := Packed.get ⟨5, 0xad20f8a60fad27241cc22918b2922983dcd0818b52507308a418820⟩ (2*q+b)
  output := Packed.get ⟨9, 0x36bafe1ed779b6e070f6bb5d7ef365afdeef37bc3de6cb6dc0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordH8_padded : wordH8.Padded := by rfl

-- (n): (1<=n)
def m0 := table 1 0x2 ⟨1, 0xe⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m0_spec : m0.Recognizes (fun v => (1 ≤ v 0)) :=
  by
  have h := (Linear.recognizes (n := 1) .le [(0, -1)] (1)).transfer m0
    (pairCover 1 4 ⟨2, 0x1b⟩ ⟨1, 0xe⟩ ⟨2, 0xffe4⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (u, i): (i<=u)
def m1 := table 2 0x3 ⟨2, 0xaa5524⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m1_spec : m1.Recognizes (fun v => (v 1 ≤ v 0)) :=
  by
  have h := (Linear.recognizes (n := 2) .le [(0, -1), (1, 1)] (0)).transfer m1
    (pairCover 2 7 ⟨3, 0x1a8313⟩ ⟨2, 0x2964⟩ ⟨3, 0xdb6db6924924b95663088⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (u, n, i): (u<i+n)
def m2 := table 3 0x2 ⟨2, 0xffff8eef55555118⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m2_spec : m2.Recognizes (fun v => (v 0 < v 2 + v 1)) :=
  by
  have h := (Linear.recognizes (n := 3) .lt [(0, 1), (1, -1), (2, -1)] (0)).transfer m2
    (pairCover 3 9 ⟨4, 0x801762354⟩ ⟨2, 0x35f58⟩ ⟨4, 0x888888887777777777777777888888885485858877777767673636231041415423020210⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (u, n, i): ((i<=u) & (u<i+n))
def m3 := table 3 0x12 ⟨3, 0xb6db6d92492491c7134eaaad34d861345650⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m3_spec : m3.Recognizes (fun v => ((v 2 ≤ v 0) ∧ (v 0 < v 2 + v 1))) :=
  ((m1_spec.reindex (m := 3) (@Fin.cases 1 (fun _ => Fin 3) 0 (@Fin.cases 0 (fun _ => Fin 3) 2 (Fin.elim0)))).inter m2_spec).transfer m3
    (tripleCover 3 7 ⟨2, 0x1644⟩ ⟨2, 0x1d18⟩ ⟨3, 0x12d650⟩ ⟨3, 0xdb6db6b6db6d924924d9e78b514cb22e9a6d504688⟩) (by decide +kernel)

-- (aux0, u, n): (aux0=u+n)
def m4 := table 3 0x1 ⟨2, 0xaaaa499aa224⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m4_spec : m4.Recognizes (fun v => (v 0 = v 1 + v 2)) :=
  by
  have h := (Linear.recognizes (n := 3) .eq [(0, 1), (1, -1), (2, -1)] (0)).transfer m4
    (pairCover 3 9 ⟨4, 0x801762354⟩ ⟨2, 0x2aaa4⟩ ⟨4, 0x888888887777777777777777888888885485858877777767673636231041415423020210⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (aux0, u): (H8[u]=H8[aux0])
def m5 := table 2 0x3fe88e0b486041480200800809 ⟨7, 0xb55a088b2ce6849d5a0884750e1bab5111bb081d399cce6849e925134a56513431620ba0a4fa8999622f991722f638ddc7467511bb08313962f30c769820886a295084a90a13b91622f7eb6fc77f79647991622fa174fa8b91622f80e028468ced844e080a63c7659b9880fa62d4ca13b55a088b2ce68434f1dc7b081d399ccd9044e36baf22b56472ca4fa87af1dab9d5a088ab5111b4750e1b8664c492d4ca13063460b22b56474f4862fa31620b9d0a088a0a4fa834f1dc73c81d394280f805cb562b9e925139cce6849880fa63c7659b4a565136c407c96e3462f06080807eb56476a2a40862f1dc78118284431620b4681d394aa4fa886f1dab690a08880e02847e41f0e7af1dab3c81d3924e02846e3462f6cb562b6a2950868cd90462c0c0e4e3462f5cb562b24295082ca4fa84e080a64a90a13467511b4280f8024284883c74e1b3464c0e2e3460b2c54a132418284224078e063460b0e284880e182840608080⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m5_spec : m5.Recognizes (fun v => (wordH8.get (v 1) = wordH8.get (v 0))) :=
  (Binary.compare_eq (n := 2) wordH8_padded 1 0).transfer m5
    (tripleCover 2 484 ⟨5, 0xad694ad6949ce529ce52ad2b5a52b5a52729ce529ce52ad694ad694ad6949ce529ce529ce52ad2b5a52b5a52b5a52729ce529ce529ce528c6107be31841ef739ad739ad6316b6316b52929420e752929420e7318a5210c62948418c420840018c42084008c6307c20f7c63083dee6b9cd6b9cd6c63083df18c63083df083dee735ae735ae735b18c60f841ef8c631841ef841ef735ce6b5ce6b5ce6b58b6316b6316b5254a4a507420e752929420e7318c5214a4218c52908310c621040108003188410800c62d6c62d6c62d6a5252841cea5252a5252841ce841cec5b18b5b18b5b18b5a92a525283a1073a9494a9494a1073a107398c529086318c52908529083188410800318843188410800108006318a429484318c6294842948418863108200840018c4218c420840008400⟩ ⟨5, 0xad2b49ca72ad2b49ca728c60f83dcd7363183e0f735cd62d8b5254941d0762d8b5254941d07318a42906218820080c6290a41886208020ad2b4ad2729ca72ad2b49ca72ad2b49ca72ad2b4ad2b49ca729ca72ad2b4ad2729ca72ad2b4ad2b49ca729ca728c1f18c1f07b9ae6b9b18c1f07b9ae6b16c5b16a4a0ea4a9283a0ec5b16a4a9283a0e6290c6290a4188201886208020318a429062188200823183e0f735cd8c60f83e3183e0f735cd735cd8c1f18c1f07b9ae6b9b18c1f07c6307c1ee6b9ae6b9ac5b16a4a9283a0ec5b16c5b16a4a9283a0ea4a9283a0e63148520c4310401018c5214863148520c431040100c43104010316c5b16a4a0ea4a9283a0ec5b16c5b16a4a9283a0ea4a9283a0e6290c6290a4188201886208020318a4290c6290a418862080201886208020⟩ ⟨7, 0x431620b999622f991722f431620bb912d5682218e3771e6449d0a0887af1dab7af1dab991622fb08313962f30c7b91622f4681d3934ee75682218bc771d1a074e58bb698208834f1dc73c81d39b916cb39a126459ccd9047eb6fc75cb562b5cb562b7f79647991622fa174fa8b91622f4aa4fa822b67339a11fad68ced847eb56474aa4fa822b56472ca4fa8436ab599a8501f00c5e23a870dbf5894aca260c68c1669e55a888dd18b6104e66c821a32607271b5d7915ab239214a843d9d5aaa29880fa686f11a04750e1b8664c494e30b53284db8d18bc38a12208ac9e925134f4862fa312742822281f224078e34f1dc724e02845d3d24e9b3101f4c9c69e3b2cdb65894aca2694fb6203e4b71a317870c142031a305bf5ab23b5152043178ee3c08c142218b105a340e9ca5527d40304040371895214269c68c5e48509110ddb485044400afc83e1cf5e3b567903a7249c05089c1014cdc6a33a88db65ad453466c823160607271a317920c1422e5ab159214a8416527d42704053034a911a24280f802e3490a3c74e1b3464c0e2e30b15284c905224078e063460b0e284880e182840608080⟩ ⟨9, 0xf1f8bc3e0e8f439fcec4e230f869f4f6793be9eeba5b8e8f439fcea047e7f1d9f4f6793bc5e2adb6ca1505b6dac4e230f869f4f6793ba1c8dbc91a1505b6daa047e7f1d9f4f6793bf1f8bc3e0c4e230f86eff7bbbdcdbedb6bb4c1e0b03808e46e3519d3e834d9ed2e9347a284bfa10fc83c1a0b04c5e2adb6cc4e230f86c2e12cb64914851c8dc1e0b03808e46e351986408ea6785c28e47184bfa10fc83c1a0b04dfefb7bbcd2e9347a29449e4d2583c1a0b04e9eeba5b8e8f439fcea047e7f1d9f4f6793be6f3397cacee73379a9c4de6d357dbe9f2f8954a5349985c28e4719449e4d2583c1a0b04a1c8dbc91a1505b6daa047e7f1d9f4f6793b9d4e5a2d080c00c8639c4de6d357dbe9f2f8dfefb7bbc9449e4d25ddeeb73b8dbedb6bb49047e3d1d8e46e3519d3e834d9ed2e9347a284bfa10fc83c1a0b04d0e833f9ecee73379a7fbf9fafc7dbe9f2f8954a534999449e4d259248d2491914851c8d9047e3d1d8e46e351986408ea6785c28e47184bfa10fc83c1a0b0481c08d06780c00c8637fbf9fafc7dbe9f2f8f1f8bc3e0e8f439fceedf6bb3d8e3f1b8bc4b5daad3686bb59aad4e9eeba5b8e8f439fcee4ebb91ace3f1b8bc46ca2db0896bb59aad4afd7aa3506532570b7aed72b75a6331588c36594d763d6532570b76413d8e4d6331588c3bbddaeb7473b99cae4aed72b75a6331588c374a8dd0a173b99cae46413d8e4d6331588c3c5e2adb6ca1505b6dac4e230f869f4f6793bbfdfafb7c994c6612fa7d3a9b4c5a2cd64b1a1c8dbc91a1505b6daa047e7f1d9f4f6793b9a44e6711994c6612f5b0dd6a355a2cd64b1bbddaeb7473b99cae4b7dbadb6c6eb71b6dab5daad3686bb59aad474a8dd0a173b99cae46fa4dbc916eb71b6da6ca2db0896bb59aad4afd7aa3506532570b7aed72b75a6331588c3a9d4aa3505d2e570b7a7d3a9b4c5a2cd64b16594d763d6532570b76413d8e4d6331588c35e0fd763d5d2e570b75b0dd6a355a2cd64b1f1f8bc3e0eff7bbbdcdbedb6bb4edf6bb3d8b5daad368ebf5babd4d5eab53a8b1d8ac3604421d0c85d3e834d9ed2e9347a2cce4b3190cbe5b2b9438184de5f371b4d86bafd7aa350aed72b75aacd629348291447439abd5aab542612c944918098340c178b82e16168885820158a85228dfefb7bbcd2e9347a2d9ecb63b0cbe5b2b944c25d2c95371b4d86be9eeba5b8e8f439fcee6f3397cacee73379ae4ebb91ace3f1b8bc46ca2db0896bb59aad4e1f0b83c0c7e3b1b8c67b399acc2f174b85b2d1648c45178b82e162c15cac55158a852286594d763d6532570b76413d8e4d6331588c3613055cad128901208602fd7cbd0f8783a1cdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b04c25d2c95d7ebb5bacd5eab53a84622d14894421d0c85d3e834d9ed2e9347a2d0e833f9ecee73379acce4b3190cbe5b2b9438184de5f371b4d86bc9e4b2390c7e3b1b8c31184c05f2f174b85b2d1648c452c15cac552a14c7c3d2914474392813c9c4d2612c944918098340c178b82e16168885820158a85228138981a0c1289012081188842200f8783a1cbbddaeb74aed72b75ab9dcae3705027d3c9dabd5aab542612c9449421f5067b41205007f168885820158a85228c5e2adb6cc4e230f86c2e12cb64914851c8dc1e0b03808e46e3519bfdfafb7ca7d3a9b4cbddeaf3788843e1d0da3d1a8b441a0cc643186408ea6785c28e47184bfa10fc83c1a0b047bbc1ecee7abd1e6f20a8182804098482210bbddaeb74b9dcae3705027d3c9db7dbadb6cb5daad368b3d9acb644823d1c8db1d8ac3604421d0c85421f5067b41205007f3b1a4ea673a1cce47138184de5f371b4d86bafd7aa350aed72b75aacd629348291447439abd5aab542612c9449a9d4aa350a7d3a9b4ca5d2a93481e0ec7439a3d1a8b441a0cc643118098340c178b82e16168885820158a852280d838340c0c8602e160a81828040984822105429d4ca541205007f2c15cac55158a8522874a8dd0a173b99cae46413d8e4d6331588c371b89c2e03d1e4f077602fd7cbd0f8783a1c954a5349985c28e4719449e4d2583c1a0b048c45e2d157abd1e6f22210c8441098482210a1c8dbc91a1505b6daa047e7f1d9f4f6793b9d4e5a2d080c00c8639c4de6d357dbe9f2f89a44e6711994c6612f5b0dd6a355a2cd64b1974b6592b76bb1d6ea562ad54a90180802005429d4ca52c15cac555228d44a15027d3c9d2813c9c4d2612c9449421f5067b41205007f168885820158a852283f1f4f87b3d1e4f0771188842200f8783a1c954a534999449e4d259248d2491914851c8d9047e3d1d8e46e35198c45e2d152210c84418a44e25118843e1d0d1c0dc6c351a0cc643186408ea6785c28e47184bfa10fc83c1a0b0481c08d06780c00c8637fbf9fafc7dbe9f2f87bbc1ecee7abd1e6f20a818280409848221078bc1deee76bb1d6ea038180a040180802005429d4ca541205007f4e26d34993a1cce4714c25d2c95371b4d86b74a8dd0a173b99cae471b89c2e03d1e4f0776fa4dbc916eb71b6da6ca2db0896bb59aad469b49a2d033194c86367b399acc2f174b85b2d1648c45178b82e162c15cac55158a852282411c8c450c8602e162210c84410984822106594d763d6532570b76413d8e4d6331588c3613055cad128901208602fd7cbd0f8783a1c5e0fd763d5d2e570b75b0dd6a355a2cd64b1582bd5cad058281208562ad54a90180802005429d4ca55228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c85421f5067b41205007f3f1f4f87b3d1e4f0773b1a4ea673a1cce47138184de5f371b4d86b351a4d06733194c86331184c05f2f174b85b2d1648c452c15cac552a14c7c3d2914474392813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc643118098340c178b82e16168885820158a85228138981a0c1289012081188842200f8783a1c0d838340c0c8602e160a8182804098482210078381a0c058281208038180a04018080200⟩) (by decide +kernel)

-- (aux0, u, n): ((aux0=u+n) & (H8[u]=H8[aux0]))
def m6 := table 3 0x7d798c882024081404000500000809 ⟨7, 0xefdfbf7efdfbf7efdd477d5dd3a6efded7753de859efdd47753dda26efde477b9dcaadefddc77c9df088efde37745dca8befddc77b9df0886fcfb98ef77bf7efdd0f7bddce42efdec777fdca94efde8f7a9de84fefde8f7d7de83aefdfb776bde84f6fd7babef1fbf7efdd47753dd3a6efdd7773fdc62defdfa7753de8594bcfb98ef27bf7efdf977c1dcac4efdc17783dc0c0efdeaf7addda2623b7b84ee17bf7efde377e3dcac4efde377e3dcac4efdf87797dcacfdf9bbabef1fbf7efde377c1dcac4efdcb777fdca94efdd47753dda26efdc4f7d9dda63efdf77773dce0823b7b98eebfbf7efde8f7d9de83aefdc4f79ddc088efde8f7d7de83aefded77adde859efdd477addda26efdd477d5dd3a64a93b84efa7bf7efdd0f7c1dce40efdf47783dc644efdcb772fdca94239fb92ee4fbf7efdddf73ddcacfefdd0f72fdce426f9bbabef1fbf7efddc77b9dce08caf7babeec7bf7efddc77c9df088efdc6f707dc60befdd0f745dce00efdddf787dcabaefdcef779dce63efdc6f78bdc644efdc17707dc080efdddf797dcacfefdf1773fdc62defded7753de859efdddf73ddcacfefddc77b9df088efdd0f7c1dce40efde377bfdca8befdd0f7bddce426edbb98ef77bf7efde477b9dcaadefde8f7a9de84f0e1bb84ef33bf70f6fb98ee67bf7efded77adde8594af7babeec7bf7efdec777fdca94aefbb92ee4fbf7efdeaf7addda26efdc4f7a9dda1befde9773fdc62d4b4fb8eeec7bf7efde97715dc62defde8f76bde84fefdc4f79ddc0880f37b84ef33bf7efde57797dce1b4adbb98ef27bf7efde47773dcaad6ef7babef1fbf7efde37745dca8befdd0f77fdce42efdc6f78bdc644efdc6f783dc644efdddf787dcabaefdd0f72fdce4222c3b84ee17bf7efdc17783dc0c0efdcb777fdca9422fbb92ee4fbf76ef7b8eeec7bf7efdddf779dcabaefddc7773dce086edbb84ee8fbf7efdc4f76bdda1b66b3babee3fbf74acbb8eeec7bf722c3b98eebfbf7efdd7773fdc62d0eb3babee3fbf70eabb8eee3fbf7efdd47753dd3a64a93b84ee8fbf7efdd0f745dce00efdc6f741dc60befdc4f73fdc088efdcef73ddce1b0e6bb98ee67bf7efdcb772fdca942243b92ee4fbf72243b8eee3fbf7efdc6f707dc60befdc4f715dc0880e1bb84ee17bf7efdc17707dc080⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m6_spec : m6.Recognizes (fun v => ((v 0 = v 1 + v 2) ∧ (wordH8.get (v 1) = wordH8.get (v 0)))) :=
  (m4_spec.inter (m5_spec.reindex (m := 3) (@Fin.cases 1 (fun _ => Fin 3) 0 (@Fin.cases 0 (fun _ => Fin 3) 1 (Fin.elim0))))).transfer m6
    (tripleCover 3 306 ⟨2, 0x111111aaa110451045aa8444444266aa8411111141510114451aaaaa00011106145868245aaaaaa51151041110545914111919aaaaaaa810404a919a09aaa9142445919aaaa092292a466a224⟩ ⟨7, 0x32e5c387060c58b1e3c9932e4c78b0e0bf7eeddb96ad5bb772f5e7b0e19c38f6fdebb72dd7af56ad4a94e9d6ad62c49b36acd99362bd6ab529c891428d09b366518b1674e70e01ca9f2a64f972cd3a3ce9c9e734a9091268c99a54684f9d3664b9525baf5c9d34076ee3c08d19f3f7d21e4779060bf8f0a14688a224588a5429870a0c07ef9ebc76e9cb86ebd2a14001025489193464b1b2c56d19b330c4c2e4e093026ed96ab5aa9aaa10c58306cd45086a29a3364c582f5cb562b54a54274c48b921e4478e448d11b3e952233a6d19d4484fa1407cf1d386cd19305c68b1a50b15284c8901c40b962a4cb15284c911203c70c0a1c305080460b1a3058a1220386081c305080c0800608080⟩ ⟨7, 0x39dded43ac7e9439c9e457bf7efdfbf7e057685e3737ee38df6afd7b12a86897bf7efdfbe819a92a4d39c9e68ea72e3c9ddbf71ddfbf7efdfbe2197af9171870376d76e370d303d87e55bd7aad2a5aad42ca5576ccd218969b1efdfbf7efdfbf7efde2c4870604ea3427879b3254b39ddb189320a91eef63f7ef0a3772ac0205efdfbf7efdfbf7efdfbf70e61fb77a398917c4dc3938ede1574ddb2312d5a110ea870fee458185eb8f8c5a95931eecd62bee3fbf7efdfbf7efdfbf7efdfbf7ee7d0073a78e1b50a53a6efdfba54813ba3efdd0a2ee73bf7efdfbf7ee1cd183258bf72a508901c3fb91204bb93efdfbf7efdfbf7122bb8111dc6f7ee305f7efdc38609dc2f7efdc17707dc080⟩ ⟨9, 0x7d3d15c0e8d3d15a6f8cc013a687d3fd3a0e79bc89e3a833c89a4c82c10864679c0c863a7b0fdb0957f0fdacd57ea3d2cd37b2352c9522bca203a273ca1e4c24410764622c0c763a63bd15c0e72bd15a6f724013a6863bfd3a0e7c191d6077d991d4177ca058c0b7c2018c077d3d13a0e7d3d13a0e7c1918c077c1918c0763bd13a0e63bd13a0e22bc8763a22bc8763a79bc8863a79bc8863a7b0fd2c957b0fd2c9563991d60772991d417722058c0b63a018c07250c1c022488c1bc2e4609d8626250918622212914a1420291461162c954a6074c9546c06ecc54e9262cc14e60649688259771687ca67628896a164a8096594839d4e34213994e1464125c0226f925bc2e6e22d86266422986224ca61765c89a6174831ca6176ab6ca6174b9672c52eb01cabd2eab4e25036075e25030175c38c100b4e3881007872c52e744cabd2e5c639918c07639918c07641258622641258622250c18622250c18622212914e14212914e14649689659649689659228f09e3a270f09a4c2411c864622910863a312625eab3f2625cb9372c642b0312be42ab32c815c0e444815a6f414b53a6832cb13a0e33840e40e38840e06f351a4b66833998b60e7b0fe56957f0fe54d57ea3e44d37b23644953148d76ab3f48d74b9374a52eb0314a12eab2c0080a575f00802bd62a924e6074a924cc062c954e6062c954e606eb9e489262b9a486062a92486062a9248603d9e82c792c1e02c573148d2eab3148d2eab228f0863a228f0863a7b0fe44957b0fe44953126242ab3126242ab32c813a0e32c813a0e33840b60e33840b60e1e8f1b63a6b8f1b44c6a11d88461e911883a4d97a3eab5a17a3cb9852914a608da9146c0561d61ab04d9ce1aab64c2c82597742c7ca67647496a164c709659852914a608da9146c08b39d4e92853994e607d3d15c0e8d3d15a6f8cc013a687d3fd3a0e62a914a6074a9146c06eb9d4e9262b994e6012bc4642218bc45e2e14408462612c044622708d43834030cc3814329923007441922e174dc310cab5a43108b941206120b32a0212078b39d4e92853994e6056454bab04dc50baab4e25036075e25030175c38c100b4e38810074ca61765c89a61748322bca203a273ca1e4c4fa61765c89261748324410764622c0c763a4f8e0fec2890e0fafc88ac52e744fabd2e5c88b346ef74fb306ec2251246422489245e2e4622c46262522846221e8f2203a6b8f21e4c6a11c76461e910763a872c52e744cabd2e5c1e8fdb0956b8fdacd56a23d2cd31ea352c95251244622251244622852914e60852914e604d97a1aab4d97a1aab4dc30baab4dc30baab62a914e6062a914e6064c2c965964c2c9659852914e60852914e604e25010074e25010073299212073299212072c0082c572c0082c570304c2a140184c2411210fc8204200fc7c002f9790c5c5f97908833b84c2a606084c24c0030080a040180802002c04e10605f04e0ec079bc89e3a833c89a4c82c10864679c0c863a628fc8257748fc7cbd3d8d5ea922c0cdea6012bc4642218bc45e2e14408462612c044622129688259189687ca6101790cab2917908b91428896a112a8096591e8f1883a1e8f1883a63bd15c0e72bd15a6f6ea3c967962a349657724013a6863bfd3a0e639911207729910e1772204c60b63a00c607169d4bab0101ccbaab628fc9657628fc96577b0fdb0957f0fdacd57ea3d2cd37b2352c9512bc4462212bc446227c1918c077c1918c073587ca6c24287ca2fc7c191d6077d991d4177d3d13a0e7d3d13a0e7ca058c0b7c2018c07250c1c022488c1bc2e3b0b03cf7358a83cc24609d86262509186221ca612eab1ca612eab7b0fd2c957b0fd2c9563990c60763990c6072c04dea602c04dea6010178baab10178baab1296896591296896594ca612e5c4ca612e5c63bd13a0e63bd13a0e79bc8863a79bc8863a22bc8763a22bc8763a4f8e06ec24f8e06ec212bc4462212bc44622708d43834030cc38144823c968e2123496044d9790cab5a17908b94839d4e34213994e14228fdb095270fdacd5709e82c8e031e02c042423d2cd322a352c95561d4bab04d9ccbaab33841e00e38841de6f351a5646833999640e649688259771687ca6652914a1476a9146117628896a164a80965963991d60772991d417101790cab2917908b9722058c0b63a018c07628fc8257748fc7cbd7439d4e34653994e1463a795c0e72a795a6f722a93a6863aa53a0e10a5036072b25030171ca6176ab6ca6174b92a38c100b10b8810073e1d4ba742f9ccba5c498d438923b8cc386005041a00e0d0419e6f709e82c8e031e02c04069a41e68051981e0e0304c38140304c3814169d4bab0101ccbaab64125c0226f925bc2e6ea3c967962a3496576e22d86266422986221e8f1b63a6b8f1b44c2c32c2a605f32c24c06a11d88461e911883a1c8e0fe1d6c8e0fa50672c52eb01cabd2eab1e8fdb0956b8fdacd56a23d2cd31ea352c9510178baab10178baab3db4838922c344386010841a00e2b0419e6f673346e2b1cb306e1d2c32c38602c32c38602a1a41e68109981e0e652914e14652914e1463a793a0e63a793a0e6496896596496896591ca612eab1ca612eab1e8fd2c951e8fd2c95210fc9604210fc96042f978ba5c2f978ba5c641258622641258622639918c07639918c07628fc9657628fc96571e8f1883a1e8f1883a250c18622250c186223587c3cc23587c3cc23b84c38603b84c3860030082c04030082c042c04c2a605f04c24c03b84c2a606084c24c03d8d438922c0cc3860129688259189687ca62f9790c5c5f97908831428896a112a8096592c0080a575f00802bd4e2a036075e2a030173126176ab3f26174b95c2dc100b4e2d810074d87d6a1d5a07d66502516896592516896594d978baab4d978baab33841640e33841640e372c52eb0312bd2eab32a795c0e442795a6f560b1342b4d8a9341d312612eab312612eab412a93a6832aa53a0e4e2a010074e2a01007212914e14212914e14251688259489687ca6212914a14202914611228fd2c95228fd2c954628896a12528096594fa612e5c4fa612e5c32a793a0e32a793a0e4e25010074e25010074d87d341d4d87d341d4ca612e5c4ca612e5c1e8fd2c951e8fd2c9510a50100710a501007498d438923b8cc3860251246422489245e2e4823c968e2123496044622c4626252284622329911207441910e17359790c5c42979088333840b60e33840b60e41204c60b32a00c60731184fe1d3f184fa503e1d4ba742f9ccba5c10840e40e2b040e06f3d9e82c792c1e02c572a1a4b66810998b60e3b84c38603b84c38603b1d4ba74359ccba5c33840e40e38840e06f371b46e2b311b06e1d35978ba5c35978ba5c351a4b66833998b60e32990c60732990c607311846e1d311846e1d2c04c38602c04c38602f978ba5c2f978ba5c10840b60e10840b60e1296896591296896592c0082c572c0082c57228f0863a228f0863a1086436072b06430171484c2a142a84c2411128c04622128c046222a030100b1082410071007ca61d2907ca250050641007050641007228f09e3a270f09a4c210fc9604210fc96042512446222512446222411c864622910863a210fc8204200fc7c00108401e0e108401e0e1e8f0763a1e8f0763a1c8e06e1d1c8e06e1d1b0d43834148cc3814128c06422188c05e2e168b03c2b100a83c1d1484c38141484c38141409c46261289046221086410071086410071007c3c1d1007c3c1d0304c38140304c38140506436070d0643017030082c04030082c040304c2a140184c2411050401e0e050401e0e06830100b050241007030080a04018080200⟩) (by decide +kernel)

-- (u, n): (Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0])))
def m7 := table 2 0x1f8478629ff900840285020080a00c28200505 ⟨8, 0x284c5d4b3c20801f285860572c2021404e4c7b4b3c2a766356498b877849774878548153564977483c2a64639491605778498b87281c1d1b565486707854815392545c5303015b327a548c53565486705693555392498d873c20211f1a18191724666e2d7a4988872891605778498b879058825756497748568f8e871666676513355e341a45460b56548153785486701e1c7f6124143d3816666e2d16666765072e7c651a01333224142308246667652c41424016666e2d3c2a6463281c626156498e877310110f2c498d871a01020089548c5356498b87168a756589498887785486707d096a380e0c310b7a5485702c2021401e2684834e588257565481533c20801f1e1c7f61167e39380e0c0d0b7d2e7c65073536344e4c7b4b7a4979482c2a642928263f25784977483c2a7663281c1d1b16667565442e69652c742b297368191724143d385654727013055204034f500f2c54717030094338161423084e58595730096f082c20424016143d381e1c1d1b24666e2d16666d2d133547341a106c6b07096a3803010200302e69651a68191724666765222a6463281c62612858605756495f4813355e341a10110f284c5d4b2c545c530705120403015b325a3a3e17161423084e5859575654555313055204514f500f4e4c4d4b2c494a48073547341a0102001a45460b440943382c4142401e263f250e3a3e1716143d383c20211f0e3a3b1716143938072e372d073536341a0133320e0c310b302e2f2d2c2a2b2928262725241423082220211f1e1c1d1b1a18191716141508130512040310110f0e0c0d0b07090a080705060403010200⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m7_spec : m7.Recognizes (fun v => (∃ x_aux0 : Nat, ((x_aux0 = v 0 + v 1) ∧ (wordH8.get (v 0) = wordH8.get (x_aux0))))) :=
  m6_spec.project m7
    (pairCover 3 447 ⟨7, 0xdf9abefd9bf531d15a5e7cbbf7efdfbc76aad8b1e1c7047e3bf347c056231d64d00edcc48edd91f5c7d941d69d8d31ab92a58b1efdfbf7efdfbf7ee3c7bc864e2f7efdfbe8d5534e0239c99e9371be68f7c7b1caf58cb0af0e63c88bbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdc9cbbaa47b131898ab1f7afdcc221d9e2b3d1e03902edc8f52641322878f30bec3f1cc6bbe2756b344d051d43126d56a1647a57aad887b660cd23e969f7efdfbf7efdfbf7efdfbf7efde0c519107932f0c2c10303bf7efdfbf7ef3a8b5a13c3cd093254b4ad8c4990e4aad1c3d5c742fce428c88a8befdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdccbf6ef473122f891370e4e0876f0aba6ed822312d5a1b0ea8787583c8b030bd71f18b52b21cc59ac563fbf7efdfbf7efdfbf7efdfb9f401029d3c70df7efdfbf7efdd4294e986834a902234288e00efdfbf7efdfbf7efdfbf7efdfb873460c962e54a0e1e4481227dfbf7ee2450111dfbf71a0c60befdfbf70e18205efdc17707dc080⟩ ⟨8, 0x9494939493929291918f90908f9392918f908c8c8a8b8e8a8b8e8d8d89898888878786866f6f747472737372717185857070848483837e828280818c8a8b8e8d898887866d6e6d6e6a6a6f6d6e6a7e80817f7f7d7d7c7c7b7b7a7a79797576787877756c6c6b6b767774727371857084837e8280817f7d7c7b7a79756c6b767877696960605e5f68686466675e5f64636366676565626261615d5d5c5c5b5b3b3b393d45464546414244444341424040433f3f58595859575752565654555a5a3a3e3a3e3c3c69605e5f68646366676562615d5c5b393d383836373637333332323b393d36373332525455535351514f504f504e4e4c4d4c4d4b4b3547494a35473434494a484845464142404443383f5859575256545553514f505a3a3e3c4e4c4d4b354734494a4831312c2c2a2b30302e2f2a2b29292e2f2d2d28282627262725251313121616151a1a1819181917172222202124241423312c2a2b29302e2f2d282627251215101110110f0f1312161510110f20211f1f14231e1e1c1d1c1d1b1b1a1819172220211f2414231e1c1d1b0e0e0c0d0c0d0b0b05060707090a0e0c0d0b05060404050604090a080807090a08030301020003010102020000⟩ ⟨9, 0x41a093cc976495389c2e1718e9e923b18ac47d3e46c6ba5e1468342e1713c9e763b1389c502809236b7d2c8e4641a095d0b7bced58ac2e17212ae9d3de0f0649a486c6b1a9a966b3321909236240d6210f7d3e4c691a0581e4f265b293cc9a359d389c4fa7d8e9eb35198ac4502811663abd025f2e502806c36a5d2c68342e1715cae7bbdd58ac321906c361a8d566b350280c663a0501e4f24fa7d3c9ea3519389cafd795302a56114ea79fcfdaaa9b7529a6d27d3e4c69179cd5e4f28240d30c19f5752c968240d30c1c0ea6f97c502811663983ce5f2e552a97698ab4f972b8552a97698d36073d9dafd7930c19f5752c969fcfd7698ab4f972b8df6f75fb77bced58acddeef6daf9d3de0f06afd7930c1c0ea6f97c9fcfd7698d36073d9d41a085e41171005a2d2e1707e2f1f0b87a3c8240d5302bde72a150552a9aaa9cddef1d8d349a064676dc7160b0198cc8a327436dcee63d9e936c37b4e53299281417e9b993d97abc8240d5302a56114ea73a9d16f1b5b468361b1d8ee32b78c2d84c25552a9aaa9b7529a6d2afd795302bde72a1509fcfdaaa9cddef1d8dafd795302a56114ea79fcfdaaa9b7529a6d2219085e41a4db5daed180c07e2fb65264f26dcee1530275c8d4ea7d86c1aaa9913ada6d205828080975485aed7030180a04903a9bede7d3e46c6b1a9a86834b2d915302c1eb14ea7a2d15aaa9d5e0da6d28240f63bc544054ea78240d5302bde72a1509fcfd52a9a55294ea750280c66379bcde4f2552a930989f4f92c96552a93098c0e06f97c9fcfd30989f4f92c96ddeef5faf7bbdd58ac9fcfd3098c0e06f97c2e1705e2f170b85a2d552a952a9bddeea1503c1dde334784cddeef3c1dde334b95e4ba5d2713a5af1963c2572a2713a5af1bbdc90a84349a0646718998180c198cc8a32220c42210198cc64326db6d60b027139e2f1783c1deef27139e2f1b95c8ba5d198cc6432188c4180c502809236240d48e46552ab75b16a2a1a6d2552a9aaa9cddef1d8ddcee130c1bfe92f97cd86c17698d1dff3d9d3a9d074731c9c870381d8ece23a380e4de6e349a1e334b95e4ba5d198ce5af1bbdc90a84b2d9130c1bee82f97ca2d157698cfdf73d9d41a0b5fb77bced58ac2e1736daf9d3de0f06afd7930c1c0ea6f97c9fcfd7698d36073d9d3c1dde334784cddeef8240f5db5c06a2f97cda6cd5d0ba661d58acd6eb612aec35320f068240d30c19f5752c962713a5af1963c2572a11084be8da3da5deef0783d0e5fb451e572a3a9d008096c385aed71d8ec0a0470361bede552ab65aed2e033d9d552a97698ab4f972b828141369b7b3d93299552a952a9a55294ea71d8ed6eb75b2d8361b9fcfd52a9bddeea1509fcfd52a9a55294ea7180c05e2fa4d25daedd86c152a975bad4ea7030180804753a9aed7502806c361a8d46834a2d1552a9c1e0d4ea7552ab63b1542a14ea7552a952a9bddeea150d86c13098bfdfef97c1d8ec743a1c8e47038198cde2f1b95c8ba5da2d153098bedf6f97c2e1735faf7bbdd58ac9fcfd3098c0e06f97c27139e2f1783c1deef0783cbe5fa3d1ddeef1d8ec08046c361aed7552ab5daec0602f97cd6eb55caea653158ac552a930989f4f92c96349a1e334784cddeef198ce5af1963c2572ad16855302c1eb14ea7bf5f9aaa9d5e0da6d23c1df05aaa1d85deef8240d30c1c0ea6f97c49a496b175a45966b33219224b588ad2210f8240d30c1c06a2f97c7d3e4c69179cd5e4f23c1dde334b95e4ba5d2713b4f82ae50e572a552a97698d36073d9d552a97698d2e033d9dcae50985625954944aa9d4ca84c2992ca451502811663983ce5f2e2713a5af1bbdc90a8441a085e41774a5daed2e1707e2f943ba4f2649a4930c1bfe92f97c321917698d1dff3d9d3a9d00809010200e071d8ec0a04018080200d168530c1bee82f97cbf5f97698cfdf73d9dafd795302bde72a1509fcfdaaa9cddef1d8db5da81c20b8dd960b0a4520260ebadc5cee647a381c20ba668180c30180260eccdd022103c1dc64676dc7160b03c1dc646718998180c49a4aab9831240c2618ac50be8d7c4f5deef321932f55451891288592c90e5f9e3e2572a3d9e82c2455c1428148240d5302aa65aa150cae51e9371c9c87038a9d4e6cf4380e4de6e349a064676dc7160b02814034166b2ac3017552a9aaa9c9d531d8d058294acf52338944a030199aa566290a451198cc8a327436dcee649a495302a964aa15032191aaa9c8d4b1d8d49a486c6b1a9a966b3b2d915302a8e42a150321909236240d6210fa2d15aaa9c7d471d8d21908b681a7e329d4e180c0fe5bc5d3f15893c1de9b886e47560b065b295d0ba661d58ac4fa7e12aec35320f067d3e46c6ba5e1468348240d5302a56114ea7160ac3a2a32a54361b0f078501d4a1944c2549a486c6b5a45966b347a381c2058c4d60b032190923688ad2210f30180260e872c5cee665b295d0b56c2958ac4fa7e12ae842b60f06198cde2f1783c1deefbf5f952a9c1e0d4ea72713b0582a1d0ddeef552a93098c0e06f97c321916ab55a2d166b3552a93098c0602f97ca9d4c984c2592c944a50280c66379bcde4f227139e2f1b95c8ba5d2e1705e2f773b9daed321913098bfdfef97c1d8ec0804010080e07bf5f93098bedf6f97c9fcfd52a9bddeea150a45201c0eb8dc560b0271388a327436dcee6271388a32220c42210219085e41171005a2d180c07e2f1f0b87a3c3c1dde334b9de8ba5d349a1e334b95e4ba5d2713a5af1bc5cd0a84198ce5af1bbdc90a84110841c20b8dd960b00783c260ebadc5cee6058280809010200e07030180a04018080200301801c0eba5d0180c2713864326db6d60b0271386432188c4180c27139e2f1b9dccba5d198cde2f1b95c8ba5d0783c1c0eb8dc560b0030180804010080e072713ae14d74b71cee6502809236b7d2c8e46552a9aaa9b7529a6d2219085e41a4db5daed180c07e2fb65264f26160ac3a2a0e0a4361b0f078501d138704c251108536c36d3953299b5da8be8da3da5deef0783d7e9b71b697abca45210e5fb451e572a65b293cc9a359d389c4fa7d8e9eb35198ac449a48c69179cd4c261b2d9130c1a258d2c96321911663983cd1288a2d157698b151172b841a08b68157c34b2592e170fe5b862bcfa7c3d9e936c34d30932993c1dde334a1d85deef7d3e4c691a0581e4f2afd7930c19f5752c96281417e9b5f2697abc2713a5af1ae50e572a3a9d09856a156e83411d8eca84cad50ab358502811663abd025f2e9fcfd7698ab4f972b841a085e41171005a2d2e1707e2f1f0b87a3c32192ab5531188c261592c8be5f7c3e1deef281402c1655aac2814552a952a9aa552a150030194aa552290944aa9d4de8f41c8e47038198cc64326db6d60b0180c05e2f170b85a2d3219152a9a954aa150321906c361a8d566b3a2d1552a9a8d46a150180c0b65ba7d3e9d4e2713a9b4d6e37160b04fa7d5caea653158ac502806c36a5d2c6834552a952a9a55294ea7180c05e2fa4d25daed0f0783a1d0e070361b0783d369b6d3693299a4520be5fa3d1ddeef0f0783a1d32994361b321906c365a2d166b3301801c0e58ac560b04fa7d5cae56ab558ac4fa7d3c9ea3519389c32190c66379bccc261a2d153098a25112c962e170b65b57abcb25928141369b4d269329927139e2f1a1d0ddeef1d8ec984ca150a834150280c663a0501e4f29fcfd30989f4f92c962e1705e2f170b85a2d47a38be8d7c4f5deef301810e5f9e3e2572a41a095d0b7bced58ac2e17212ae9d3de0f063d9e936c37b4e532998240d30c17ace12c963a9d1e9371c9c870381d8ee6cf4380e4de6e369b0c69179cd5e4f2349a1e334784cddeef281417e9b993d97abc552a9769898bd572b83a9d0985625954944a1d8eca84c2992ca4511b8dd1663983ce5f2e198ce5af1963c2572a41a085e41774a5daed2e1707e2f943ba4f2641a093cc976495389c2e1718e9e923b18ac4110842c24279e4281449a49530275c8d4ea70783c34162c13c301732191aaa9913ada6d205828080975485aed7030180a04903a9bede160ad44fe6ec7c70380f079f8a28f374de6e3c1dc64676e47560b0160ad44fe50bf470380f079f8a27da84de6e3c1dc64676dc7160b03a9d16f1b5b468361b1d8ee32b78c2d84c2549a496b175a45966b38ac501c2058c4d60b03219224b588ad2210f592c8260e872c5cee621908b68157c34b259180c0fe5b862bcfa7c65b295d0b56c2958ac4fa7e12ae842b60f063d9e82c2455c1428148240d5302544054ea7803fd44fe50bf4703851a8df8a27da84de6e7d3e46c6b1a9a868343c1dc646718998180c30180be5f7c3e1deef2e1715cae7bbdd58ac28141369b7b3d93299552a930987abd52c961d8ec984c2592c944a1d8ede8f41c8e470381b8dcc66379bcde4f2198cde2f1783c1deef2e1705e2f773b9daed2e1713c9e763b1389c0783c2c162793c28143219152a975bad4ea7030180804753a9aed7271388a3274b71cee6271388a327436dcee61108536c36d395329911084be8d6cb90ba5d0783d7e9b71b697abc0783d0e5f713650a843a9d008096c385aed71d8ec0a0470361bede0f07944a26eb7470382713864326e37160b00f07944a250a8470382713864326db6d60b00783d369b6d36932990783cbe5f6cb64ba5d1d8ec08046c361aed72814034166b2ac3017552a9aaa96a2a1a6d268b414acf52338944a532999aa566290a451502809236240d48e46271388a32220c4221065b293cc94eb21389c4fa7d8e9e632758ac41108536c34d309329949a4930c14bb012c960783d7e9b5f2697abc3219176985d25d72b83a9d00809010200e071d8ec0a040180802001d8ed6eb75b2d8361b321916ab55a2d166b3592c81c0e58ac560b0180c0b65b57abcb2594fa7d5cae56ab558ac281402c1655aac2814552a952a9542a14ea7532994aa552290944a51a8d44a250a847038502806c361a8d46834271386432188c4180c4fa7d3c9e4ea75389c0783d369b4d26932993219130984ba5d2c961d8ec0804010080e07160ac3a2a32a54361b0f078501d4a1944c2549a48c69131240c26147a38be8d2f230ba5d321911663451891288301810e5f431790a8441a08b6812d200b2592e170fe5b3f168fa7c3d9e82c24279e428143c1dc6467269d8180c3a9d074731c9c870381d8ece23a380e4de6e369b06c6b1a9a86834349a0646718998180c0f0783a1d32994361b32190c66331188c26130180be5f2f178ba5d2e170b65b2d168b2592814034162c13c3017271388a322b934221005828985625954944a03018a84c2992ca451281402c162793c281427138643226934180c03018984c2592c944a1b8dc9236240d48e46198cc8a32220c42210219085e41171005a2d180c07e2f1f0b87a3c1d8ec743a1c8e470381b8dc6c361a8d46834198cc6432188c4180c180c05e2f170b85a2d160ac3a2a0e0a4361b0f078501d138704c25110842c240a88c2814110841c200687c180c030180804010080e070f0783a1d0e070361b0783c34160c85430170783c2c160a85428140783c260e0903422100783c1c0e06834180c058280809010200e07030180a04018080200⟩)
    (lowerCover 2 149 ⟨8, 0x949392918f908c8a8b8e8d898887866f6d6e6a74727371857084837e8280817f7d7c7b7a79756c6b76787769605e5f68646366676562615d5c5b3b393d3637333245464142404443383f5859575256545553514f505a3a3e3c4e4c4d4b354734494a48312c2a2b29302e2f2d282627251312161510110f1a1819172220211f2414231e1c1d1b0e0c0d0b05060407090a0803010200⟩ ⟨9, 0x255289349245208f47235188b45225108743215088341205007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b0502410070301408030100400⟩ ⟨7, 0x39b7ecafab7e86392be6963b5e0af8b1c0c78c7df9b04788575b1404de0f863e293dc3b631da475c7d91e83ad9a71b4d0ae4a9d4c6a31d3833913c4ee49ccdefc7963de05c673231caf58a2964eea9bc3efb1c462e31c221dab3c3e795c08e01cbb72a479904c8a823e28f2e3e1938216001b061fafaa3ab31689abbe824e20ca88ed18ad26cd09c3dea5a2adab1a13e687941264bb61e9183e669a56c9641892e56954239f8f847232b8e88a8b7e65eb77039cb13821f117649e137455bb61211aa3686d5073e3d607403ce843c14e1b60457185e7d68c649540e62a53a666b158d1e0d2a442111a23800d073058c972a507091e28401224090d260c60b0e182020a0c080⟩ ⟨8, 0x283a5d383c187716284a68483018174f3c2f6c633b3a72386b4576433c2f646346346a3246348c876b346a32949168486b348c872811100f4645867c1514584c22626160226283291514130424376735464576431d53520b6b45867c6b4576431211755e92455c4303025b543c18171671458e43469344434645867c92348a871d1c1b1a1562832971348887289168486b348c8722626160072b73601d02555446908b878f4a784846346a321562616089458e43228d6f6046348c873051504f46348b877f201f1e3c2f64632262832928115f5e30348a871d020100893488876b45867c7406824c2c0685042214584c2214130422628429156283290706824c0302010030812e2d4e2b6960240a47084645807c0341401e7f651b1a1514584c1211100f30457e7c3018174f71457d7c12277b7a2279594c3b4a78483c187716464576431211755e0e0d0c0b07375735742b73600e0d310b3018504f2c064d4c3b4a49483b3a7238302f642d7134703228274b252437363522626f601d206e6d3c2f6c636b346a322811100f2c2b6960284a684824376735463466321d201f1e1d651b1a192f64631562616028115f5e283a5d38070a230830455c4303025b540e3e5a1a2214594c0e3e3d1a2214584c07375735072b56291d0255541d53520b3051504f4e064d4c12274b253b4a4948240a4708464544434241401e3f3e3d1a3c181716221413043b3a393807373635303433321d0201000e0d310b302f2e2d2c2b2a2928272625240a23082214210403201f1e1d1c1b1a19181716151413041211100f0e0d0c0b070a09080706050403020100⟩)
    [[], [true]] (by
      unfold Machine.forward Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel) (by decide +kernel)

-- (u, n): (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0]))))
def m8 := table 2 0x7b879d6006ff7bfd7afdff7f5ff3d7dffafa ⟨8, 0x284c5d4b3c20801f285860572c2021404e4c7b4b3c2a766356498b877849774878548153564977483c2a64639491605778498b87281c1d1b565486707854815392545c5303015b327a548c53565486705693555392498d873c20211f1a18191724666e2d7a4988872891605778498b879058825756497748568f8e871666676513355e341a45460b56548153785486701e1c7f6124143d3816666e2d16666765072e7c651a01333224142308246667652c41424016666e2d3c2a6463281c626156498e877310110f2c498d871a01020089548c5356498b87168a756589498887785486707d096a380e0c310b7a5485702c2021401e2684834e588257565481533c20801f1e1c7f61167e39380e0c0d0b7d2e7c65073536344e4c7b4b7a4979482c2a642928263f25784977483c2a7663281c1d1b16667565442e69652c742b297368191724143d385654727013055204034f500f2c54717030094338161423084e58595730096f082c20424016143d381e1c1d1b24666e2d16666d2d133547341a106c6b07096a3803010200302e69651a68191724666765222a6463281c62612858605756495f4813355e341a10110f284c5d4b2c545c530705120403015b325a3a3e17161423084e5859575654555313055204514f500f4e4c4d4b2c494a48073547341a0102001a45460b440943382c4142401e263f250e3a3e1716143d383c20211f0e3a3b1716143938072e372d073536341a0133320e0c310b302e2f2d2c2a2b2928262725241423082220211f1e1c1d1b1a18191716141508130512040310110f0e0c0d0b07090a080705060403010200⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m8_spec : m8.Recognizes (fun v => (¬ (∃ x_aux0 : Nat, ((x_aux0 = v 0 + v 1) ∧ (wordH8.get (v 0) = wordH8.get (x_aux0)))))) :=
  m7_spec.compl.transfer m8
    (pairCover 2 149 ⟨8, 0x949392918f908c8a8b8e8d898887866f6d6e6a74727371857084837e8280817f7d7c7b7a79756c6b76787769605e5f68646366676562615d5c5b3b393d3637333245464142404443383f5859575256545553514f505a3a3e3c4e4c4d4b354734494a48312c2a2b29302e2f2d282627251312161510110f1a1819172220211f2414231e1c1d1b0e0c0d0b05060407090a0803010200⟩ ⟨8, 0x949392918f908c8a8b8e8d898887866f6d6e6a74727371857084837e8280817f7d7c7b7a79756c6b76787769605e5f68646366676562615d5c5b3b393d3637333245464142404443383f5859575256545553514f505a3a3e3c4e4c4d4b354734494a48312c2a2b29302e2f2d282627251312161510110f1a1819172220211f2414231e1c1d1b0e0c0d0b05060407090a0803010200⟩ ⟨8, 0x283a5d383c187716284a68483018174f3c2f6c633b3a72386b4576433c2f646346346a3246348c876b346a32949168486b348c872811100f4645867c1514584c22626160226283291514130424376735464576431d53520b6b45867c6b4576431211755e92455c4303025b543c18171671458e43469344434645867c92348a871d1c1b1a1562832971348887289168486b348c8722626160072b73601d02555446908b878f4a784846346a321562616089458e43228d6f6046348c873051504f46348b877f201f1e3c2f64632262832928115f5e30348a871d020100893488876b45867c7406824c2c0685042214584c2214130422628429156283290706824c0302010030812e2d4e2b6960240a47084645807c0341401e7f651b1a1514584c1211100f30457e7c3018174f71457d7c12277b7a2279594c3b4a78483c187716464576431211755e0e0d0c0b07375735742b73600e0d310b3018504f2c064d4c3b4a49483b3a7238302f642d7134703228274b252437363522626f601d206e6d3c2f6c636b346a322811100f2c2b6960284a684824376735463466321d201f1e1d651b1a192f64631562616028115f5e283a5d38070a230830455c4303025b540e3e5a1a2214594c0e3e3d1a2214584c07375735072b56291d0255541d53520b3051504f4e064d4c12274b253b4a4948240a4708464544434241401e3f3e3d1a3c181716221413043b3a393807373635303433321d0201000e0d310b302f2e2d2c2b2a2928272625240a23082214210403201f1e1d1c1b1a19181716151413041211100f0e0d0c0b070a09080706050403020100⟩) (by decide +kernel)

-- (u, n, i): (((i<=u) & (u<i+n)) & (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0])))))
def m9 := table 3 0x7bb19b01f384d8a09900000000018bfe7d6d25796003febec98334cc430301f7fbe7aff3fe9ff443f3083e201803feabfff8c20fe2 ⟨9, 0xdc6e371b8dc6e371b83c6e24bb8323aa16e93239e16e63239e16e64eee30db84c14ec8523c6e253b8323e224f73e6e0abb83494ca8aa69443650f68c409d7b76ee301b86c3aadee96c39edee66c39edee64eee2efb84c1eaed2d4c19eed154c19eed1534910a8a134910a8a13235624d43235624d44c112c8434c112c8437b6e355b86938f532769443530f69443530f2dee28db8900be882e900ae882a900ae882a7b6e347b86938f2f9fbd6e355b8c838f5327bd6e30fb8c83d308f37b6e355b86938f53274eee25db84c1ea372ddbee253b8db6ce24f7bd6e347b8c838f2f9f3c6e139b8321352c9b7b6e33db8693d32b4c694432f91694432f91c8443530fc8443530fc8443650fbcc409d7b69443659168c409d7b16e5aa91d7de58de6cc833f08cec833f08ce69443530f69443530f4c19e37154c19e37156933f2b476933f2b47c84432f91c84432f91db6b624d4db6b624d4db6b6e2d431eb48ad3322552c94322552c94d8356ced4d8356ced4900af1a2a2d0ac2500052931e2a0a2902500168af1a2a7d8ac250034c43370f6ec409d7bbd6e30fb8c83d308f3da6e249b8d63d218f302ee247b8128061083bfee349b8b6bd330f37b6e33db8693d32b4c7b6e1ebb8696d5e4f3da6e34bb8d638f399f6933f2b476933f2b474eee0abb84c14ca8521cee071b81a8dc68362dee27fb8904c27c7ebfee341b8b6b8f299f3c6e253b8326ce24f7bd6e347b8c838f2f9fc84432f91c84432f91c84436591bcc409d7b32257189431a549d17d8ee311b8d83e2cef7d8356ccd46bb548ad37b6e2f1b868b8c9ce27b6e34db8696bf3b9f696bb3b91696bb3b91696bb359168eb89d7b18ee263b816cc2552f16c7a551d16c7a551d69443350f68c409d7bc9b3ed6cec933c8acdc833f08cec833f08ceb6c432991b6c432991b6c42f991b64409d7b326b624d4326b624d4326b6e2d431eb48ad3c833ecacebcb3c8acdd633e18ced633e18ced633e12ce6eb3c8acd12c1a110512c1a1105b6b3f30ceb6b3f30ceb6b3ed6ceb633c8acd6933ecb4768b3c8acd696ade4ce696ade4ced64433991d64433991d644337916ec409d7b696ada0ce68eac8acd9047a7c6d9047a7c6d1a8cc68321a8cc68329047a3e6d2d478de6c052931e8c0a290250039292022a38a902500168af1a8c7d8ac25004c110a8434c110a843051babc6d0a1b8de6c168aeb68c7d8ac25003499ee4666e99c9d5516c7aa86d7dc78de6c1ac36b2c62f43430c516c7a3f1d7dc78de6c051babd1d0a1b8de6c1ac1909051ac190905168aeb62a7d8ac250014ee24db81421e1c861cee161b81aabd501c7b6e30fb8693d308f3bd6e33db8c83d32b4c28ee30bb84b936c72b142e61cb8142e61cb81aa9d50161aa9d50166933f08ce6933f08cec833f2b47c833f2b474ba56c7184ba56c71818ee28db8168be882ebd6e355b8c838f5327168ae882a168ae882ac8443530fc8443530f12c1a6b4212c1a6b422dee13db8900bd328e900ad328c900ad328c18ee27fb816cc27c7e16c7a7c6d16c7a7c6d18ee263b816cc2552f16c7a551d16c7a551d05ee303b8051fec12f051bac11d051bac11d1cee10bb81a80508832dee28db8900be882e900ae882a900ae882a05ee351b8050474e2e052934e2a052934e2a02ee26db8128066b342dee263b8904c2552f3e6e159b834aad46aa18ee27fb816cc27c7e4eee25db84c1ea372d3c6e259b832136352b7b6e34db86938f3b9fa7ee049b8a508846213e6e34bb834b8f399f1cee26db81a8066b3416c7a7c6d16c7a7c6dd0ee349b8c9bd330f37b6e347b86938f2f9f3c6e139b8321352c9b18ee2e9b816e8ae72fd0ee341b8c9b8f299fbd6e33db8c83d32b4cc16e271b8af8466e8e9047a551d9047a551d34a8946a134a8946a17ea4134327ea41343216c7a3e6d7dc78de6c4c19e37154c19e37153225635183225635184c19e2d152399c9d14694433b91694433b9134c43399134c43399134c4337916ec409d7b1ac1a6b421ac1a6b421ac1b1d422f418050469443359168c409d7ba543446c6a543446c6a5436b2c62f43430c5142e732b861ae4deb7c9b3f30cec9b3f30ce694432f91694432f914c19eed154c19eed15322552c94322552c9416e5ae71d16e5ae71d052e510b8052e510b8c833f2b47c833f2b47c9c432991c9c432991c9c42f991c94409d7bc833ecb47bcb3c8acdafa926e8cafa926e8cafa931e8c0a29025000530410c00530410c012c1a6b4212c1a6b4212c1b1d42024180504531b8e11d811b8de6ca5484ba322f484045c900af1a8c2d0ac25004ba571894282549d1734b3e13476eb3c8acd106e105b80d874e81c0d85ce8160d85ce81639292028c38a9025000da41f8320d240045c34911b8a16e9108adbbfee317b8b6bd2e14c3e6e0abb83494ca8aa28ee315b84b9dad58976ee311b86c3e2cef77b6e30fb8693d308f34eee30db84c14ec85228ee30bb84b936c72b6933f08ce6933f08ce18ee11fb816e0d1a8e106e03fb80d8743c1cc16e303b8af9fec12f05ee113b80521d108676ee301b86c3aadee9bfee2fdb8b6b8efb27b6c42fb0fb6c42fb0f3e6e25db8349ea36793c6e153b8321d94075b6c42f90fb64409d7b3499e36663499e366632185406032185406032185fe60319848a5fbd6e2f1b8bcb8c9ce24eee2efb84c1eaed2d3c6e09fb8319349c4c4c19eeb152399c9d1418ee2e9b816cc2e72f16c7ae71d16c7ae71d34d2ee4666ed2c9d5532356e2d431b548ad36933da14768b3c8acd12b1d90c60231c30c505306b0c00a30424bfb6b3ee147b6b3ee1476c39edee66c39edee66c39edce66bb9c9ce5b6b3ed747b633c8acd34910a8a134910a8a14b986d5684b986d5684b986d368281848a5f6c356ced46c356ced46c356ccd46bb548ad36933ecace68b3c8acd4c112c8434c112c8434ba56c7184ba56c7184ba56c518282549d174c112c243239108a4216d691a8c16d691a8caf9bac11daf9bac11d0d85c3c160d85c3c16af9babd1d0a1b8de6c052e510b8052e510b81ac1909051ac1909051ac1abb052f4180504349108ca16e9108adb0da42b8320d240045c16d6ab68c7dd682500143044cc0143044cc012c3446c612c3446c612c36b2c60243430c514306b0c061b0424bf5ed5f7049dc1ab71b8052e6acb80a2e4deb73499e2c666e99c9d5516c7aa91d7dc78de6c142e5beb8142e5beb81ac3675521ac3675521ac36a7522f43430c5142e574b861ae4deb72c2db70b4dc2d771b825af3703adc0ef71b805306a2c00a30424bf07afb703edc0ff71b85eacf70b1dc2cb71b8576e267b8531fe452f3e6e0f7b834d40d079a7ee071b8a54c868362dee13db8900bd328e7b6e29db8693d2934c14ee1e3b81401d960602ee1dfb812bb994213e6e29bb834bd2914c531ba451d531ba451d34d2cd06634d2cd066a54846832a54846832900ad328c900ad328c24110a84324110a8436933e93476933e93471430596c01430596c012b1d94c612b1d94c634b3e914734b3e914740ee15bb8390454a8e18ee28db8168be882e76ee1f3b86c3e1b2f73e6e28bb834b8e87271cee26db81a8066b34392914a8c392914a8c168ae882a168ae882a6c355b2d46c355b2d46c39dd6e66c39dd6e634c42870f34c42870f052e5beb8052e5beb81ac1a6b421ac1a6b4240ee283b839046802e3e6e159b83494d46aa39292802a39292802a3491146a13491146a118ee13db8168bd328e28ee139b84b9352c9b168ad328c168ad328c4ba552c944ba552c942dee27fb8904c27c7e9047a7c6d9047a7c6d18ee27bb816cc2787e16c7a786d16c7a786d14ee1c1b81421dbe861cee277b81a88a753905ee271b8050466e8e052926e8c052926e8c02ee26db8128066b3440ee267b8391fe452f1cee071b81acc868362dee263b8904c2552f2b6e25db8241ea372d3c6e259b832136352b9047a551d9047a551d3c6e253b8323e224f77b6e251b86938e232714ee24db81421e1c861cee049b81a88846213c6e24bb8323aa16e93e6e249b834bd218f305ee04fb80501c4c0602ee247b8128061083391ba451d391ba451d391b8e11d389b8de6c1ac8468321ac8468321ac84ba322f484045c9047a3f1d2d478de6c2c473700cdc1ab71b82419e37152419e371532256351832256351832256331831a549d172419e2d152399c9d1420c4f70b4dc2d771b83235624d43235624d469442230f69442230f142e61cb8142e61cb81ac3446c61ac3446c634b3e18ce34b3e18ce3239e16e63239e16e63239e14e631b9c9ce534b3e12ce6eb3c8acd053044cc0053044cc012c1a110512c1a110512c1a0f050241805041aa9e06162f29c301553292028c8129025004b985fe60281848a5f7f6e13fb87ea4934367ea41f8320d240045c18ee0b3b87d8bc24105ebeb7049dc03771b84c1108c43239108a4276ee1f3b86c3e1b2f77b6e1ebb8693d1e4f36933de4ce6933de4ce14ee1e3b81401d9606786e1dfb864bb9942176ee1d9b86c3a9d6e96c39dd0e66bb9c9ce53e6e1c9b86eb8c9ce220b87700cdc1ab71b805ee1c1b80521dbe861cee007b82f004040025b7b7049dc1ab71b834a89b8a16ea888adb1eb6b70b1dc2cb71b86c355b2d46c355b2d46c355acd46bb548ad36933da0ce68b3c8acd20b33700cdc03771b81430596c01430596c064b1d94c664b1d94c664b1d90c60231c30c51eb137049dc03771b81430584c061b0424bf2c2fb703edc0ff71b85eaf3703adc0ef71b81eaef7049dc1ab71b8052e574b80a2e4deb707adb70b4dc2d771b825acf70b1dc2cb71b81cee161b81aabd501c576e15bb8530454a8e3e6e159b834aad46aa28ee153b84b9d940751aa9d50161aa9d5016532914a8c532914a8c34a8946a134a8946a14b98540604b9854060106e13fb80da49343618ee13db8168bd328e4eee0abb84c14ca85228ee139b84b9352c9b0da4134320da413432168ad328c168ad328c4c110a8434c110a8434ba552c944ba552c94106e127b80da4922360da4122320da41223218ee11fb8168bd1a8e168ad1a8c168ad1a8c0d85c3c160d85c3c1605ee117b8051fd147e051b9146d051b9146d05ee113b80521d10861cee10bb81a8050883106e105b80d874e81c40ee101b8391fcfa7e391b8fa6d391b8fa6d3e6e0f7b8349e8d0793c6e0efb8321d8ca750d85ce8160d85ce8160d85ce6160d05c3015391b8e06d389b8de6c079af700cdc1ab71b83499cd0663499cd06632184ca6032184ca6032184c460319848a5f1a8ccba322f0cc045c2dee0b3b82d0bc24102c15f700cdc03771b82b6e0abb82414ca85228ee09fb8281349c4c2592b7049dc03771b8241108c43239108a4220903703edc0ff71b81e8f3703adc0ef71b81cee071b81a8dc68361a8cc68321a8cc683218ee061b8168bc582e168ac582a168ac582a14ee04fb81401c4c0602ee049b8128884621106e03fb80d8743c1c0d85c32160d05c301505ee027b80a04424100783b700cdc03771b805ee013b80501c100602ee007b8020040400⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m9_spec : m9.Recognizes (fun v => (((v 2 ≤ v 0) ∧ (v 0 < v 2 + v 1)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = v 0 + v 1) ∧ (wordH8.get (v 0) = wordH8.get (x_aux0))))))) :=
  (m3_spec.inter (m8_spec.reindex (m := 3) (@Fin.cases 1 (fun _ => Fin 3) 0 (@Fin.cases 0 (fun _ => Fin 3) 1 (Fin.elim0))))).transfer m9
    (tripleCover 3 755 ⟨3, 0x5924969c6a34d46ab6618d351a8d469a69b4d5b6db4926924969b6892492612498422d32d35235249234da56c8da51c69a56dad3649269364864929a6130c30b89a69a91a8d46a48e34e349389b51b49a69a8e26d2b6d4e269a69a695b6a69356db6db6db6da6d249249a6926134d2e369369b49344924930929a6893082834634ac8e29234e271c4d592491a7134ab4adb6db1a8e44eb913249249b4924d92492124c924924929a4c30d85a4e389b4934a471c4e471c4e269471c4da4e44da4d2b6db6da9a4e389a695b534adb6db6db6db6db6d369a49b4d349869a4da434da66930a688650b6471c4e352489aaad8e389924da49364909924929b0c29a51c7134d2b6d4d556db6db4d34c368650b638e2669b0c29aaad345650⟩ ⟨8, 0x944a939291908f8f8f778f8a8a9090908b8b94949494230a77770a0a5f5f8c8c91919192929293939315156f6f0837376d6d9392918f908c8b8e8d8c8b8a8a898887863d3d1d1b71718584838281807f7e817d7c7b7a7979787777767979487576766e6e8d8e8d8d868c8a75768b8e8e735e5e738e8d8878867886788988878988878987898887866a6a020074737271706f234a6e7273716f6f234a006d6e6a6d6d6c6b6e6a6a0202002b742b747472726060858281817f8282807f7f7c7b7a85707a8570847b7b7a708483848380807d7c7d7c7d3333292975756c6c6b6c6b06066b7472737183397e393b3b7e7e11110c0c363632857084830e12120310107e8280817f7d7c7b7a79756c6b76787769605f68676665646362615d605e5f485e675d5c5b5b3d5a165a3e5a3e1643444338464644383f3f59585756555453525551504f5a3a3a3c3c4e4d4c4d4b4a494a484d4d47474948493169246766676268646666626162615c696569656569605e495f48106868646364632861682a632a646366676562615d5c5c5b5d4b4c5d4b5c5b32015b32464544434241403f3b393e3d3c1d1b374546424409433f3b3a39383b393a3e3c3d381e1c1d1b363733363536343733323332450b4542402c4142402625262c4140415956555356545553504e59574e585957525654535451500f514f500f4c4b4c473435473401000135343545464142404443383f4e585758520413055204514f0f4f585957130504055256545553514f505a3a3e3c4e4c4d4b354734494a48312c2b302e2f2e2d28272c2a2b292a292f282627252625161524232423191a191722202120211f2414141e1d1e1c1d1b0e0d31302f2d302e2f2d2731312c2a2b29302e2d302e2f2d282725282627251a191817131216151408111a181917131213121614150810110f0310110f1a18171822211f2220211f1e1c1b1c1a18191722201f2220211f2414231e1c1d1b0e0c0d0b0c0d0b06090a07090a0803020e0d0b0e0c0d0b070506040705060407090807090a080301020003010200⟩ ⟨9, 0x6df37b5da6cf63af709ab65ae8e1ab60d71eec89db6318f7718dc7eab53a8d3e689d6b22eb5880dd637483ab66036b6128084a015e37d50dfb8dc6e371b8dc6e34da5d268f71a2d0e833f9ec684b191784917178ac4e230f86c2e0f0982c0e02ff7ebedeaf04ebbdf09d7bba5d49d1f37e733b9b276573196b9ddb2f9a2717b326f25ee37194c8596f24520e4ef991c913af641066e371b8dc63c258e825429f4ea6d337146a2ee2934aa45068144a1d0b713fdc4f6793b9ccfa71379b4d66972a593a26b568116e245b859eca45b1d988b64b113ac16fb6dae8f6c22b36d56e271041969b4114bf6122d7ebc143783eba02aaad2a86f9d54ea41862d44243adc6e371b858d6eb412ae008ae0dac862ae6aab1bd63b8dc6e370bdac0497abc1dee371b8dc6e371b8dc6e371b8dc6e371b8dc4cf71b8994c6612f974b6592bdc4a7712893c9a5525926e247b87f3edfafc0d008b1018104a01030c03c18ff22be5f0f77b3d5e8f378bc9e0ef772f5f40d23905daec753add2e471939c4e827381bee1061ab71229047e3c6f8d486371c35466304e8bc30e11d379b019b88943a211187c34940d8b4549d141e8eb71135a2d771b8dc6e371b8dc42e124584429cce727397710782c180504582bd5cad562ad54a9dc6e13e9e4ea7137b853aa146a65229540934923d1c9146a4134984ca312e954b253708bdc2250e88432290bb84220dbc493537142dd51115b6da58ac882401f0fdb2d268339a2cf22b3594d86b351aed522b4d9641660301ac96431808c70c3157649352e970b937add66b1592d968b5dc6e371b8dc6e371b8dc0f5884906b0980c3608497ebd5e0e877b8dc6e0b0be1f0ff71b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8416e37081dc200fe7edc6e0f9b83dee0f4793e9e37077dc1d8ebb8dc16cb25a09174bc022e15b705529950a4582b834a24f281349c4cdc6e0e872381b4e26e379b0ca730c1a4ce683303cd60cdc1ab71b832188c06330914be391c0dc6db8dc0c4602f176e06a331a0c85227140985a2b160ab7024dc09444231092c9449069208c43239108a421e8f0743bdc6e371b8209007db81fee371b8dc6e371b8dc6e041b80fee03a1e0e6e370130a0442410dc6e036190b0682e180a82f7009dc0280e080303c1c0cdc03771b802ee007b8020040400⟩ ⟨10, 0x2a8c4740c21cda75a9a59ed81ba57f9e581a629453c99a90354f0978e0952a8d8758d61cdb960db82c499260eb1f897259556a4c4a78c2441a78d1a553cb0a5d704f0ada19da4f07da497a6ac7da45786a97479573319727957046181ba57f45581a62944f07da197a4f07da197a4f07d5ed7a6ac7d5e5786a9745c573319725c570441648d165441648d165441648b165435648ad62398fd7acfc314fb7acc246181ba57f45581a62944219c78d9b3419a78cbc1cd645a9651cd645a9651cd64599651c16458d625dcfd75cfc2ccfb75cc22ccc475cc22ccc475cc216458b70567285827ec565c58b70562805827ec56dcbeb68bc461a3b65d346181b657f46181b657f288339800865c649606365c589605665c589605646181b8a7445581b86714219caea6f3419aaea6c9ed148f5169e5148f1129dd077bd06791057bccd1f846259251f846259251f8461252549046115214743a0d91b2e8370d8eb1cd0c60d0e1cd0c60d0e1cd0c9050e1c10c9010a5dce5784e42cce3784d64f0468e0484f0468e0484f046890486ac4688c446a83a7c039318377c03516458abd3a72858ab9c171493731bd29092730e865c58abd3a28058ab9c125093731bd0d092730e84e538ab53623d38236ac65d95a408628195a3c8225190978780d18f9787416595659887299565186715905b9852918f5b96d318997c035318997c0352ccd8784d62ccd8784d62e8990d8eb2e8990d8eb318b079570318b079570314c47acc2314c47acc2790cf7bccd790cf7bccd340be78cbc340be78cbc6dcbeada6c461a3a16b1a68beb68bc9eda3b65d3a68cfa94cd9edb5a85b46dcbeb68bc461a3b65d3318b05c570318b05c57053cb076d704f0ad645dabcabe758d6b82ee60db8a68beada6c9eda3a16b12a8305382e1cc8e4dd4d6dccfac1fb461b5a2a6216458b70567285827ec5714930c80c290920c8081f981bc57f4918168a941855e9a2562755e006679ed149ea319e5149e22e9dd079ae29791059adfba68cfa94cd9edb5a85b4bbccf73ccdb3db5629b401c067352c1480259d2aa74cfadccd8cdb5a25b46dccfac1fb461b5a2a626dec06d8cd462f06c9b4bbcbeae26cb3da3a3ab153c99260354f0972589546114a2a3146114a2a311b03e1ac3c1846a17c692896f9507465ddd938b4a74beaca6c8cda39f2b12aabe758d61ceee60db8a68beada6c9eda3a16b19ed81a16749ed81a1674bb4d8a98d6b95b98f9b86dcbea64bc455a3a61a14219c78d9b3419a78cbc6debdae66c462eca36b19ed81b8a749e581b86719dd9caea6f7919aaea6c1cd38ab5361c138236ac1996f7796d165dd745dc462e8a1274456e8a0e71422eb9fa6f342ea9fa6c16595a408672995a3c8271590978782918f978749ed81b657f9ed81b657f46181a167446181a16749ed81ba57f9e581a62949dd9c78d9b7919a78cbc46114a2a3146114a2a319ed14a85169ed14a85164f07d6457a4f07d6457a16595745881659574588462e8a3674462e8a367446181b657f46181b657f46181b8a7445581b86714219caea6f3419aaea6c1854b7001b2754b6fc17166888658872a8886186716e77a185292e67a16d139293b9280fd273b82a340beaea6c340beaea6c790be78cbc790be78cbc9ed81a16749ed81a1674b950c8f90eb950c8f90e461149ea31455149e22eb950c8e90eb910c8e50a421079ae29341059adfbb8ce57c4e4af0e37c4d6b82d260d0eb82d260d0e9ed81b8a749e581b86711cd384dd361cd384dd36b82d29050eb7ed29010a9dd9caea6f7919aaea6c1cd38ab5361c138236acb7ad1784e4b76d0784d65dc420bc412cc400bc2eb76be784d6b76be784d6790beaea6c790beaea6c2cc300bc2e2cc300bc2e340cf9adfb340cf9adfb65c58b70562805827ec5250930c80c0d0920c80804947b6c5608d47086c51495e9a25600d5e00667174c1748bf16d316092f1b0ef56c2a1855a528276dccfa94cd461b5a85b4a68cfac1fb9edb5a2a6224430a8d6b4e48e8edd80d033730e80d033730e819833980081646496063a68beb68bc9eda3b65d32916f978742916f9787446114a851646114a85161854b5281b1854b5281b9ed14a2a319ed14a2a3128833540e865c644ed4165c584ed3a65c584ed3a164589605616458960569ed81b657f9ed81b657f1495e92a561495e92a562916f5b96d2916f5b96d1996f95074165dd938b40d0330c8080d0330c8081996f7796d165dd745dc16595745881659574588058b7a7d6d048b58d5dc1b0064b52c184024ad2a16595938861659593886288339800865c649606365c589605665c589605605825b600804822b5c6304947b5c5604947b5c5601c0692c041480292a4946181b597f45581b569416cf8608f916cf8608f94219c7819b3419a780bc16cf8a04f9380f8a00f6354f2754f11a0f0754bf461148f516455148f112421077bd06341057bccd9d914b51169cd14b4d129c107aed069b905aeccd9ed14a85169ed14a85168cd14a25168cd14a2516461149ea31455149e22e421079ae29341059adfbb3d81a3a74b3d81a3a748cd14b51168c114b4d128a907aed067a905aeccd462cc6c916462cc6c916b3d81a3274b3981a2e71b359c9f66fafd9a9f66c65d959388665d95938868cd819f2748cd819f2741ced260d0e1ced260d0e9ed148f5169e5148f1124e5388ed8d4e5388ed8d1ced29050e1c2d29010a9dd077bd06791057bccd4e5388dd8d23d388d98bb3d1462916b3d14629168cd819d6748c1819ca718a99c9b66f7a99a9b66c5ded1784e42ced0784d610c427b9760c4407b96bb3d145a516b39145a1121495e59d5f1495e59d5fb350758506afd05584cd1495e5815f00d5e5755c462cc45d16456cc44d12422cb33906342ca338cd1846017c5e1846017c5e65d95a408628195a3c82184602785e274602709b25190978780d18f978741384d0f44c0fc4b0f43c049479a93a08d479a5c10380d94dbd02c0a94ce81857e80d022757e808fe139f4188da0fdf31885316595659887299565186715905b9852918f5b96d048848d588048848d588048848858808c8487d861855e4ad5f1855e4ad5f038797b18502c767b16d1855e8755f2755e8715c16458b245672858b22c57149328c0c2909228c08138f54cdfd0fcf34cd2c1a0c1754bf1a0c1754bf340cf7bccd340cf7bccd0fcef3b82a0fcef3b82a790cf9adfb790cf9adfb7d4f5739fd07cf37392c16458abd3a72858ab9c14f046258484f0462584871493731bd29092730e822147b1c5621547b1ac51e80d9840c1dc0a984084f046124486ac46114446a83a0d839318370d83504884b108608c84b0c82038795307802c76530741f87d9207b4907d91a1b475742e61a2e9722e4ae16595b088672995b048271590954782918f954747d4f5078f407cf307804790cf7bccd790cf7bccd0c4307b96b0c4307b96bafccf584cdafccf584cd07c067392c07c067392c7e2016652822e006642a164588293a72858821c171493549bd29092548e87e2012292822e002282a048f87fcf908cf87f8f6038f24d4f102cf04d4bf318990d835318990d8357a8cfaeccd7a8cfaeccd342c0338cd342c0338cd340cf9adfb340cf9adfbafcbe9f66cafcbe9f66c0fc3e0f43c0fc3e0f43c0d16f978740d16f978747a8be9b66c7a8be9b66c2cebe784d62cebe784d6790beaea6c790beaea6c2916f5b96d2916f5b96d02cb77b16d02cb77b16d0fc064cd2c0fc064cd2c342bd9fa6c342bd9fa6caf0d87c4d6af0d87c4d6340be78cbc340be78cbc2896f7796d65ddd745dc9b8cfaeccd9b8cfaeccd340beaea6c340beaea6c2c4ed55ceb1f956525551996f95074165dd938b453cb076d704f0ad645da2a8307656b1cc8e64dd86dcbeae66c461a3a36b19945515053970511404f2c4beae26c1f9a3a3ab11b00692c041840292a499b8be9b66c9b8be9b66cacccfadccd9d9b5a25b4292b57a16d292b57a16d6dcbeada6c461a3a16b12a8305382e1cc8e4dd4d19ab5a4d6d166b4a1ddc16595938861659593886accbeaca6c9d9a39f2b1a68cfac1fb9edb5a2a627b42594ce87b42594ce8a8025934e88882293141290330c808290330c8080b42c2ec2a07429224270753e7205e0693e7189b074192241b074192241b221477113a21547709c1074192001b068191fc171e80d3a5bd1dc0a3a4e87e1ad31c4c22dac31c3c65c58abd3a28058ab9c1971922785ea09922709b25093731bd0d092730e84e538ab53623d38236ac520846258870c8461d866f879611853a8766116d9fd7d0f44c8357c0f43c10c420bc410c4400bc2e1f914aae3149114aaa2e47507832292e905831fba74cfaa5fb8cdb58fe622c499260eb1f89725955244a9aa1f94e4a68b6a76a4d8a98d6441b98f9b86dccfa94cd461b5a85b453c99a90354f0978e09524430a8d6b4e48e8edd8199f2508e8166a24fd4146114a851646114a85160b42c0ac2a074290a027a80b7a7d6d888b58d5dc058c14c8bf049314c12f7e2016652822e006642a1f8464992549046489214743a3b11b2e8373b0eb4410c43d0e4350c42d0a398e535ce4314e335cd66a4c4a78c2441a78d1a5a74bea70bc8cda3a6dd32c4b076cae1f8ad644ac8cd81a6d7f8cd81a6d7f2a8a9550a71cca6514a5a68bea64bc9e5a3a61a153cb0a5d704f0ada19da9dd9c78d9b7919a78cbc2a8302402e1c08e2348c8cd81a597f8c181a56948a99c7a59b7a99a7a4bc1996fa4d6d165dda1ddc16595a1d8816595a1d884f07da497a6ac7da45785dc420bc412cc400bc2e6a9747957331972795701dcb76116d1dcb76116d65d957458865d95745887253e4f45e7253e4f45e16595a408672995a3c824f07d6457a4f07d6457a71590978782918f978741f981a3a741f981a3a741f923525251f9235252546181a367446181a36744f07d5ed7a6ac7d5e5786a9745c573319725c5701f981a327449181a2e711855e92a561855e92a564759c9f66f2e99a9f66c1855e9a2562755e006679ed14a2a319ed14a2a3165d956598828195651861cd3864d8d1cd3864d8d251905b9850d18f5b96d1cd386398d1c1386318b5dc425b1762cc405b16b0d16f5b96d0d16f5b96d9d914a25169d914a251616688a1d8816688a1d884f07da197a4f07da197a46181a167446181a16741cd384dd361cd384dd36048f84c0f9048f84c0f91f9234992549123489214751c3b11b2e91a3b0eb46181a127445581a0e719717e141029717e141024219c9fa6f3419a9fa6c9717e80d02a097e808fe5dcfd75cfc2ccfb75cc2138f5078f40fcf3078042e8ed3b0eb2e8ed3b0eb16cf8a04f9380f8a00f69fdf4188da835f318853354f2754f11a0f0754bf340be9fa6c340be9fa6c83455188538345518853318b05c570318b05c5702916f978742916f978742cc305b16b2cc305b16b2e8be9f66c2e8be9f66c0fc06078040fc06078049d9819f2749d9819f2749ed149ea319e5149e22e9dd079ae29791059adfb889479313a889479313a9d9819d6749cd819ca711cc6f514711cc6f514711f87d6447b1f87d6447b9c19c9b66f9b99a9b66c1cc6f6f0711c06f6ec6d790cf9adfb790cf9adfb889479a93a881479a5c11495e92a561495e92a56048df040e1048df040e18780d94dbd7b40a94ce81495e9a25600d5e00667564b77896d520b5661dc2c60f2bcae1fa661f0ac995751ac3c971df17c6928833540e865c644ed416dccf991fb461b597662174156cc1316c114240f01ccb6c053149af4444f2c4cf98dfb1f9b596e621dc25984081dc259840829033730e829033730e82e025560e82202251941198339800816464960636a4d86e8d6441b9465b82c4be97cbc1f9a395dd31b00692c041840292a490d16f978740d16f978741fa471f07b1fa471f07b52084661885208466188461149763146114976319719217c5e9719217c5e1284625848128462584865c584ed3a65c584ed3a1f91496e311f91496e312e0259680822022964632c49955ceb1f8975255519833540e8164644ed41244305382e4e48e4dd4d22147964562214796456164584ed3a164584ed3a1f846525251f84652525221475193a221475193a4410c4650e4410c4650e164589605616458960564e5384dd364e5384dd3644164699654416469965048f8674f9048f8674f91f98195d7f1f98195d7f1855e92a561855e92a562916f954742916f954742896f9507465ddd938b402c2594ce802c2594ce81996f94874165dd944b4174c1678bf16d316752f165959448616595944861b055941e61845185e4f65d959388665d959388605825934e8048229314107c060780407c0607804049479313a049479313a01c0692c041480292a491fa479207b4924791a1b5dd202c91f2cd1e2c8a7476452e61a2ea442e4ae4611490e314551490a2e149004450214900445021cd0c9050e1c10c9010a16cdf424e116cdf424e14210783a2934105839fb1490040d0200d003fcfe048df7dce108cdf7d8dd7d4f5739fd07cf37392c038d419cd302cd219c135dce5784e42cce3784d616cdf388e1380df378dd7d4db328da07cd932853354d4344d31a0d2344138cd148fe318cd148fe314410c8f90e4410c8f90e461148f516455148f1124e5388ed8d4e5388ed8d4410c8e90e4350c8e50a4f0468e0484f0468e048421077bd06341057bccd4e5388dd8d23d388d98b888848d588888848d588441648d165441648d1658cd148ca318c1148be2e4e46f8b6274e46f8b627441648b165435648ad621f846259251f846259258a9077f2297a9057f1fb4e46f8a22723c6f89a25166094fd3a166094fd3a398e57c4e4314e37c4d64f046890486ac4688c4410c427b9760c4407b96b6a83a7c039318377c035074190a01b074190a01b88884885888808487d861855e4ad5f1855e4ad5f074190701b0681906017048f84c0f9048f84c0f9878797b1857b4767b16d1855e8755f2755e8715c1f87d5ec7b4907d5e61b5dd2039d1f2cd1e39ca7475745c61a2e9725c4ae165958658872995861861857e85e151857e85e1516cf8674f916cf8674f9715907a1852918f7a16d1857e85a152757e85213048df848e108cdf844dd7d4f5078f407cf307804038d4098d302cd20981316cf83e8f9380f83dcf6139f479e100fdf379de6354f2300f11a0f0300bf2ea0f2e4ae2ea0f2e4ae3a8b76116d3a8b76116d1a015344131a01534413340cf839fb340cf839fb07ccb3285307ccb32853835750f43c835750f43c0d033730e80d033730e80c4300bc2e0c4300bc2e2e8cf831fb2e8cf831fb398fd7acfc314fb7acc21f84612525490461152110d207ea0b0c51e7e9f94743a0d91b2e8370d8eb166098293a72a09821c11497e141021497e141020753e81c5e0693e8189b16cdf168e116cdf168e171605549bd29204548e81497e80d0200d7e808fe7e2012292822e002282a048f87fcf908cf87f8f6138f54cdfd0fcf34cd2c038f24d4f102cf04d4bf2e8990d8eb2e8990d8eb7a8cf7f1fb7a8cf7f1fb0c4a97e9f90c4a97e9f97e1ad54c4c22dac54c3c16cdf7dce1380df7d8dd7d5f4188da07df318853354d419cd31a0d219c13291f2548e8291f2548e8314d87c4d6314d87c4d6318997c035318997c035340cf7bccd340cf7bccd0c4307b96b0c4307b96b22c2c2282a22c2c2282a02cc14d4bf02cc14d4bf7b4b77b16d7b4b77b16d22c2c6642a22c2c6642a2e8993b0eb2e8993b0eb1dc253a4e81dc253a4e8314d835cd6314d835cd6314c47acc2314c47acc22e8b05c4ae2e8b05c4ae7a8be7a4bc7a8be7a4bc2cca939ca72cca939ca71a0c1300bf1a0c1300bf2916f7a16d2916f7a16d0fc5579de60fc5579de6318b079570318b079570790be78cbc790be78cbc2cc300bc2e2cc300bc2e2e0b77896d220b5661dc2ccd8784d62ccd8784d6340be780bc340be780bc1b1751ac3c185df17c690e0b05c5700e0b05c5702896f7796d65ddd745dc268b076d70128ad645da2a8307656b1cc8e64dd82ccc475cc22ccc475cc22e8cf584cd2e8cf584cd2a8d8758d61cdb960db81a0c1754bf1a0c1754bf6dcbe750bc461a3601d30fc55188530fc5518853174c1748bf16d316092f1b05515053184511404f65d957458865d95745882a8c4740c21cda75a9a502c1519c1302c1519c132c4cf73ccd1f9b5629b407c067392c07c067392c0581517013048111680f01c067352c1480259d2a22cc831c3c22cc831c3c29033730e829033730e872cc85443c725434f46919833284087286427c207253e7205e71d3e7189b714930c80c290920c808521477113a70d47709c11854b7001b2754b6fc176f80d3a5bd3a80a3a4e84e46f6f07123c6f6ec6d6a4d86e8d6441b9465b81a015344131a015344136dccf6d8cd461b56c9b4174156cc1316c114240f461146c916461146c9166c4cb6c053411af4444f6b9ad31c4c325ac31c3c4f046124486ac46114446a83a0d839318370d8356a4c46a0c2441a7699a52c4be690bc491a3689a144164681654356467d62058c1678bf049316752f4759c2f59b2e99a2f4bc1b00601404274020040022c2c6642a22c2c6642a1dcb71d4741dcb71d474220846618822084661881859217c5e1859217c5e65d956598828195651861cd3864d8d1cd3864d8d185922785e275922709b1287d6457a1287d6457a251905b9850d18f5b96d1cd386398d1c1386318b1f914629161f9146291622084625882148461d861e879611851dc766116d1cd0c60d0e1cd0c60d0e16cf8608f916cf8608f9461816017f461816017f1857e141021857e141021397d0f44c0fd7c0f43c1287d5ed7a11c7d5e5785dc425b1762cc405b16b0fd750f43c0fd750f43c0ed745c5730e1725c5700d16f5b96d0d16f5b96d2cc305b16b2cc305b16b1cd645a9651cd645a9651f9145a516491145a1121495e59d5f1495e59d5f1cd64599651c16458d62048df168e1048df168e147507585062e905584cd1495e5815f00d5e5755c1b0ef56c2a1855a5282756425560e852022519412c4ed55ceb1f95652555244a9550a74e4a6514a522cc854c3c22cc854c3c29033548e829033548e80b4c85443c075434f46919833540e8164644ed4153c99260354f09725895244305382e4e48e4dd4d02cb75307402cb7530741854b5281b1854b5281b1f923525251f92352525521475193a521475193a4e46f514714e46f514710b4c85103c075435006919833508e8164644fd410753e5005e0753e5005e164584fd3a164584fd3a0753e4f45e0753e4f45e4f046258484f04625848164584ed3a164584ed3a4e5384dd364e5384dd3602cc14d4bf02cc14d4bf058b74d074048b54b8b40fc064cd2c0fc064cd2c074190a01b074190a01b058c14c8bf049314c12f048844b886048844b8861b0064b52c184024ad2a139293b9280fd273b82a1f92349925491234892110d2039d1f0c51e39ca74751c3b11b2e91a3b0eb4410c4650e4410c4650e4611445d164551444d12411004450241100445024410c43d0e4350c42d0a16cdf424e116cdf424e1421073390634105338cd4110040d02405003fcfe398fd30cfc314fb30cc2048f83e8f908cf83dcf6138f5078f40fcf307804038f2300f102cf0300bf0fcef3b82a0fcef3b82a2e8ed3b0eb2e8ed3b0eb3a8253a4e83a8253a4e80c4a939ca70c4a939ca7398e535ce4314e335cd616cdf388e1380df378dd370db328da330d932853314d835cd6314d835cd6354d4344d31a0d234413340cf338cd340cf338cd330cb32853330cb32853324c831c3c324c831c3c318990d835318990d835290330c808290330c808314c430cc2314c430cc202cc1300bf02cc1300bf2e8be2f4bc2e8be2f4bc0fc06078040fc06078040b42c2ec2a07429224272e8b02e4ae2e8b02e4ae2e0b72d874220b52acb42cca92c8a72cca92c8a72c4b02bcae1f8ad1f0ac220842ac86220842ac862a8a92a0a71cca6204a52903328c082903328c080e0990d8350e0990d83528833284082806427c20184602785e274602709b26899260351289725895250930c80c0d0920c808244302402e23c8e2348c22c2c2282a22c2c2282a02c250240802c2502408074192241b074192241b2208421c862148420c821cc6f204711cc6f20471074192001b068191fc171f87d1f07b1f87d1f07b1e8791d4781dc761d4741cc6f1c8711c06f1b86d1b03e1ac3c1846a17c691a01519c131a01519c1319833194081646415c6307c551885307c55188531846017c5e1846017c5e174151701316c111680f1645815c561645815c5601c5515053148511404f1384d0f44c0fc4b0f43c128461244811c461144410c420bc410c4400bc2e0fc3e0f43c0fc3e0f43c0ec3a0d8390e0370d8350d0330c8080d0330c8080c4300bc2e0c4300bc2e0b42c0ac2a074290a02702c150981302c1509813058250900808c220842007c060780407c0607804074190701b06819060170581505013048110400f0380d0240c02c0a0240801c060140400c0200400⟩) (by
      unfold Machine.compare Cover.check
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
      apply pieces
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (n, i): (Eu (((i<=u) & (u<i+n)) & (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0]))))))
def m10 := table 2 0x2 ⟨1, 0xfa⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m10_spec : m10.Recognizes (fun v => (∃ x_u : Nat, (((v 1 ≤ x_u) ∧ (x_u < v 1 + v 0)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = x_u + v 0) ∧ (wordH8.get (x_u) = wordH8.get (x_aux0)))))))) :=
  m9_spec.project m10
    (pairCover 3 448 ⟨9, 0xdbed769b3d8ebf5db0d96db55a9d469f5bacd5e9b4ba4d1e8b43a0cfe7b1b8cc5e2b1388c3e1b0b83c260b0380bfdfafb7abc5dee975ce6773795cc65ae776cbe6b3394c85e7277cc8e4af78fc75429f4ea6d328d45a4d2a9141a051287429fcf6793b9ccfa71379b4d66972a5dc6e167b2d8ecd64b1582df6db5d1ed96ab75a6d161afd7abb55aa4eaa752a8d6eb55cacd5ead5899cca633097cba5b2c95ca65127934aa4b2491bf9f6fd7e406050081bfdf2f87bbd9eaf479bc5e4f077bb9f4ed763a9d6e97238dc4e87037dc3229047e3d1a90c6e39198c45e191d8943a211187c362d158a44e170984429cce7273960f058341160af572b558ab552a53e9e4ea7136a75428d4ca452a81269247a39228d4826930994625d2a964a22d12874421914854220dbcdc50b7544db6d2c5b2d268339a2cf66b29b0d66a35daad365b3192c86331d8abb5d2e172b759ac564b65a2d588c26030d82125faf5783a5f20902803f9f8f87b3d1e4fa783b9d8ea5b2c968ba5e01170ac5529950a4582b9449e50269389874391c0da71371bcd865399a4ce68331ac186a32188c0633097c72381b8d86230178b86a331a0c85227140985a2b160a848251108c424b2512490462191c8845210f4783a1d904803e1f8803e1d0f070261408848201b0c85834170c05416090501c100607838180d02ee007b8020040400⟩ ⟨1, 0xfffffffffff7ffffffffffffffffffffffffffffffff5fffffffffffffffffffffffffffffbfffffff7ffd9ffffffffffffffeffd9fffdcc⟩ ⟨9, 0x3e01a5a0629c49e3106d81b3c06649beb06d3e01a640629c81f71f40818e0062d1bcdcdf8a01b300654c4aab106d81b2406649ff11356496710f46496710f454bb2aaed54bb2aaed583e76ef756be5d77d29bb1e2ed29bb1e2ed8f01b6a065843b6930583e768f7583e768f73c01aea068391edc46838f2dc3a838f2dc3a2d0b4dcb72d0b4dcb729a95f6a729a95f6a7648b6b02f648b6b02f8f01b56065843b0fa7ca01b6a06c1c3b6930ca01b3e06c1c73371b8f01b6a065843b69306d81a6c06649fe0535df81a6406db6f1f71fca01b5606c1c3b0fa73e019b4062999d88d98f01b4c065847319761e8f34a3a948f119242d3e71af75b3e5d77dca01b3e06c1c73371bde81a5806d8471fb1b0381a56061c009debacb81b5806aa473171b8f01b4c065847319768f01a3a06586fa331bde81b5a06d843b1fa76d818e006649bcdc6d582b31952582b319522681898062292c864a3c01ad60683ce2cc82cb81b5006aa43b09a73e01a640629ef1f71fca01b5606c1c3b0fa7c1be70f7fc1be70f7fdd81b4006dc482b91f8f01b260456c38cd0d8f01b5c06586eb1da72481a72061ece25d37586e70d7f56ee5d77dc1be768f7c1be768f7583e70f7f583e70f7fc1be76ef7c13e5d77d582b31952582b31952c1ab336aec1ab336ae6496604f46496604f41ec165cfc1ec165cfc586e71d7f586e71d7f583e768f7583e768f7583e76f7f56be5d77d1ee2a8efc94e28bc5dc1be70f7fc1be70f7fdc296b8a7dc296b8a7dc296b2a75329458a4db6c5f6a7db6c5f6a7c1be76f7fc13e5d77d29b1588c329b1588c3db6c6bca7286c458a429b1748c328315d6fe838f34a3a3b0f1192407b52f83a0e35119242081a5e061fb01f4be26819ca0622b91ae1e8f01b3e0658473371bca01b4c06c1c7319763501b3a066319eb5332481aea061e91edc46ca01b6a06c1c3b6930582b336ae582b336ae22b61ae1622b61ae16c1ab31952c1ab319523c019b8068391d90ce838f190c7838f190c71e8f2dc3a1e8f2dc3ac1be768f7c1be768f71c39ec56c1c39ec56c2481ad6061ece2cc822481a72061ece25d371ec165cfc1ec165cfc0881b320607a0ead372681978062280976ba1ec16cc611ec16cc613c01aea068391edc46838f2dc3a838f2dc3a0881b66060786f644607b53643a07b53643a0381ac6061c00ac561583e70cf756be5d77d1fa65f49a1fa65f49ac0ab2a6aebf2b058abc1ab336aec1ab336aeaa2b316aeaa2b316ae582b2b75256ab058abd83e71f7fd83e71f7faa2b2a6aea8ab058ab586be32ae586be32aed83e71b7f5b3e5d77d83c16cc6183c16cc61aa3e7097faa3e7097f29ec5f6a729ec5f6a7c1ab2b6aec12b058ab63316b4ff63316b4ff29ec6bca7286c458a4d82b1faaed82b1faaeaa3e7017fa8be5d77dd82b1e0ae5b2b058ab1c39ddee81c39ddee8586bd5eae56ebc58ab22910864222910864283c160c613b414bc5d07b52f8c70e351192422bda7e9f3a3d8269d1ec160cfc94c14bc5d0797eacfc0797eacfc0797e94fc0e17cbc5d22b9d76e822b9d76e81e8f2843a948f119241e8f34ac7948f11924648b4dc2f648b4dc2f31b524c3a3035119240797e94610e17cbc5d2d166c0575b165d7481ec168e6194c14bc5d1e8f284c7948f119243c01a720683ce25d3740819c2062d381acdf2481ad6061ece2cc826d81a6c06649fe05353e01a68062999e09338f01b5c065843b1da7bc8187206b90dc6c354081b5a062d43b1fa72681ac6062280ac561d481b5806c0c73171b8f01b56065843b0fa73e019b4062999d88d92481b22061eeab13371ec16cc611ec16cc61d481b5006c0c3b09a7ca01b4c06c1c731976cd01aca06a586ec8ce110190c060c080c81e0c32e4e420ab2ce6720c050c8160c050c81631b524cc7303511924838f34ac73b0f11924b940cea423a40ce6726331748c334315d6fe6a97cc4fc9297cbc5d2d2b1e1525b2b058abcb81b4606aa472bb7640818e0062d1bcdcdf3501b4406631eaa1a18a01b400654c82b91f8f01b3e0658473371b6d81b3c06649beb06d3501b3a066319eb533248199e061ee7198ce582b336ae582b336ae1101842060c0803e1ecd01b3206a5a0ead3708819820607b017ebe2d0b570b75b0b458b48a01b300654c4aab10cb81b2c06aa43b2b304081a6c062d1fe047eaa3e72af7aa3e72af73e019bc06299e9a479ca01b2604c1438cd0d6d81b2406649ff11353e018d2042819ccc65aa3e700f7a8be5d77d2481b22061ece313371ec1712fc1ec1712fc6496720f417165d6f383c165cfc83c165cfc9432d94429432d94421ec160c6194c14bc5d6496604f46496604f42d3e71f7f2d3e71f7f2d2d5acb72d2d5acb7583e71d7f583e71d7f64965eaf417165d6f32d3e71b7f5b3e5d77d22b9ec56c22b9ec56c22b9ef76c3a39ce6e6c1ab31952c1ab3195229b1608ff29b1608ffc0ab316aec0ab316ae1ee2b12fc1ee2b12fc6496710f46496710f4583e70f7f583e70f7f29b1588c329b1588c307a657e9a07a657e9a583e70d7f56be5d77db93d86c9fb93d86c9fb93da7e9f3a3d8269d1fa670a9a47264bc98c0be7097fc0be7097fc1ab2b752c12b058aba5b52c8c7a5b52c8c7c0be7017fbf3e5d77d2993da4512993da4512d16604572d1660457134240c55031500c062993e44512813c584ea5b52f8c70e35119241c39ec56c1c39ec56c07a341a8f07a341a8f1c39ef76c01b9ce6e67181a76066aa0e11374081900062d5e8b07ebc8189806b94e8864a3c019b8068391d90ce8f01af00658472e7762081a34061f839460c0381a2e061c45954354081aee062d472e37642819c4063186da6ce2481aea061e91edc468a01a420654c81631f4081ae8062d43adb302681ac6062280ac5612d57cb0572d57cb0576a97e10fc6a97e10fc582b2e752582b2e752b940c8642b940c8642188b4dc2f188b4dc2f838f190c7838f190c72d2b2e3522d2b2e3524281ae0063186ede4640819c2062d1bdacdf24819b8061e91d90ce35019b4066319d88d931b52de3a31b52de3a1e8f190c71e8f190c72d0b5acb72d0b5acb731b51a6c731b51a6c754a9562a754a9562a71e8f2dc3a1e8f2dc3a6331588c36331588c354bb222ed54bb222ed07a66149a07a66149a2d3e6daf72d3e6daf722b9ec56c22b9ec56c3c01ad60683ce2cc822481ad4061ece2d2822081a16061fb0214be1ec16d2611ec16d2612681ad006228de8d6783c16cc6183c16cc610881aca060786ec8ce07b52c8c707b52c8c70381ac6061c00ac5612d57ec0575b57dd748582b15f5256ab058ab1c279549f1c279549f29a96bca72829458a41fa35468f1fa35468f1c279409f01a78269d07a36788f0e235188b4525c0cb2032540c06aa2b2bb52aa2b2bb5254a96b8a754a96b8a7582b2b6ae56ab058ab63316b4ff63316b4ff54a96b2a75329458a4648b6b02f648b6b02f63316aeff34315d6fea597eacfca597eacfc54bb2aaed54bb2aaedaa2b2a752a8ab058ab6313ea14d6313ea14d54bb29eed533b1d6ea2d0b4dcb72d0b4dcb76313e9d4d3413c584e1ed0598c71ed0598c7648b6982f170b4582b0c0503e160c0503e16a597e94fc0e17cbc5d22b9d76e822b9d76e807a657e9a07a657e9a22b9e92e83a39ce6e62d165ea575b165d7481ec168efc94c14bc5d22bda8d4422bda8d441fa66149a1fa66149a22bda8b443a3d8269d07a36868f0e235188b4525c089603254080405a1c0c240308c0c061fa65369a47264bc981a2240c880309c0c06362500c93032480c062d0b460b75b0b458b41ed0684c794d0519241c3d86c9f1c3d86c9f0c32e80420ab2ce6721fa347c8f1fa347c8f361ac0c55030200c061c3da7e9f01bd8269d454f80c32031500c0607a667a9a0e264bc981a25c0cb2032540c061fa36788f47235188b4281a760631a0e113726818980622ce8864a3c01a720683ce25d373881a6c06189fe05353e01a68062999e09333e01a640629c81f71f8f01a620658439f1302081a5e061fb01f4be268187206228dc6c3583c165cfc83c165cfc3e01a5a0629c49e3104081a58062d471fb1b088188006078387c0c0381a56061c009deba95019ba0694341944a24818ee049491c34199432e4e420ab2ce6726ab524cc792b51192422b6246163a3602612058280c55030200c066313e44513413c584e8a01a420654c81631f8f01a3a0658472331b2081a34061f839460c582b232ae582b232ae8c01a2e0650c595435454540c32030200c06648b4602f170b4582b8a01a260654c4a23104081a1e045b438cd0d54bb218ed533b1d6ea0881a160607b0214be134240809031500804268180a043a00802003197e10fc3197e10fc22c0c864222c0c864283c160cfc3b414bc5d29b1608ff29b1608ff22c0cea423a40ce6721896604f41896604f4364040c55031500c0629b1600ff28315d6fe2d2b1faae2d2b1faae3197cc4fc3017cbc5d29a95f6a729a95f6a71fa65f49a1fa65f49a583e5f0f7583e5f0f722bd86c9f22bd86c9f18965eaf417165d6f3150a40c880309c0c06133c80c93032480c0629bb1e2ed29bb1e2ed2d2b1e0ae5b2b058ab1c39ddee81c39ddee829bb1dced283b1d6ea07a347c8f07a347c8f1c39dd2e801b9ce6e626819ca0622b91ae1e71819c4066a86da6ce40819c2062d381acdf35019bc06631e9a47911019ba060c341944a24819b8061e91d90ce6d818e006649bcdc6d35019b4066319d88d922b61ae1622b61ae162d2d5acb72d2d5acb76ab51a6c76ab51a6c76313da4516313da45111019a2060c3419a4a248199e061e91d98ce0c32d9a420c32d9a421e8f198c71e8f198c70c32d94420c32d9442648b4dc2f648b4dc2f1e8f190c71e8f190c76331588c36331588c308819840607a0d7a820c0503e160c0503e1608819820607b017ebe0797d7a610797d7a612681978062280976ba1a2e40c32031500c062d2d570b75b2d458b4152cc0cb2032540c0654a9562a754a9562a7582b15eae56ab058ab50a79549f50a79549f54a9550a75329458a41fa35468f1fa35468f132880c55030200c0650a79409f01a78269d152700c32031500c0607a65369a0e264bc981a25c089603254080405a500c93032480c06152440c32030200c061fa35208f47235188b452240c880309c0c063621c0c240308c0c06110190c060c080c81e42819080631a0cfa824081900062d1fcb07e3197cfa613197cfa613e018f606299e8b8793c018ee043b11c341922910ea423a110e67238818e006189bcdc6d361ac080903020080435018d2043419ccc650c050c8160c050c8163197cc4613017cbc5d2993cb8512993cb8510c050b6160a85026122d164b0572d164b057059580c55031500c062993ca4512813c584e2681898062292c864a2481890061e91c76462291086422291086422081880061f8387c0c1e8f0763a1e8f0763a0381872061c0dc6c351a0cc0c32030200c06188b4602f170b4582b150a408280309c0804130940c240308c0c061101842060c0803e1e030180c06030180c06088183a040e06c34190301808040301808040c0502e160a8502612088182006078381a0c058280809030200804038180a04018080200⟩)
    (lowerCover 2 787 ⟨1, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffdfafffffafa⟩ ⟨13, 0xa0850228033fb9fa4fae7cb3dd9eacf3e78f3c09dbcec27553a09cc4e3e7133839bd4dca6d73649ae4d5269934699e4cda66132798fcc5e62330a981cbf65ed2ef9744b865b72d5967cb1e57f2b7958caaa543298947ca1e50327c93a49b64d126092cc94649924591ec8d245f22790fc86642720e904c80e3f91f68f8c7a23bd1d58e7c7263851bb8d946b234d19d8cbc6463131838bec5da2df1698b2457e2af1528a6c51a27b135896c49e243119887c42a1ff0f6878439a1c10db869c33218b0be85d42ca1550a284d424e11b08583fc1da0db06582fc1660a104a821c0f606b030814c08a0390158064019ffcff67f7bfa5fc4fdc7eabf35f92fc37debed5f5afa67cfbe5df22f887c0bdddee0f667ae3d5dea4f4b7a0bce9e68f2d793bc81e32f12786bc21dfeef8778bbaddc6ede76bbb45d92ec475f3ae1d60ea97523a7dd36e967493a3dd14e8673fb9e9ce8e6e734b98dcbae57726b915c7ae3671838a9c48e1e70bb845c16e036feb7ddbe2deb6f2b77dbacdce6e236f1b6cdaf6d43685b38d936c6b621afed766b6b589ab4d546a73519a7ad3769934b5a50d2268e3459a20d0a68233f99f0cf0673b3899bccd5665b311976cb5657b29d942c9b649b235908c7e63b31bd8d0c5f62cb151896c4461e30d1856c2460eb05d822c0b602affd7f2bf35f5af897babd45e6af11778bb65d7aea5740b955c6ae116f8b765b82da96c4b5c5aaad3d692b3f59caccd65cb2a592ac8162eb105842c095f4af1576ab9d5bcad65672b1957aab4556aa9553ca97548aa31508a7d53b29c14d2a6252da95149ca4752028e9462a2d512287d432a1050327fd3f29f24f5a7913ba9d84e9a7293869bb4da26b134899e4cc26413109824bea5dd2de96a4b0a5692a29484a024dd2629294922471230910485a4152008f747923b11cc8df46ca34d1988c545fa2e11648a9450a25d12088b441a1e90ec86f43421910ba854425a10d076833417a0a904481c40a203500c8003fe9fe0fe07ea3f21f78fb27d43e79f2cf8c7c23df9ef4f747b53d89eb4f4e7a23ce1e54f207893c21df8ef07733b79dacecc7623ae9d50e9874639f1ce0e607283901c64e2670e3849c10dfe6fa3789ba8dc26db3699b30d8a6bd35c1abcd526a134d9a4cd1a68634099f0cea66d333197ccae6513261910c7e63931898acc4a61e30c1844c1a60730097ecbea5ec2f19774bae5d12e61710b7c5b42d5968cb405992c81620b025772b915a8ac455c2ab1540a9254429e14d4a5e5272919474a2450c28314049ee4f2276139c9c24db26a93349904c125c92c49564a124c124491448423f91e08e046a23191648a444b222910086c42e214909083641220610208023fa1fa0fb07c83de1ec0f4c79a3c61e08ef076e3b01d58e9073e3971c88e3470a3801bd8dd46de3681b10d6c6aa34f1a48d046743341970ca064a32018e0c5c6263101868c206082ff17c8bc45d42e216e0b5859e2c91600ae85662ae1550a9053c2981498a3c5142861418a044fc27c13b89cc4dc26a13389904ba256127092448223b11a88c044e22110d084c41a20810187f43f01f30f607943ba1d70e8872c3901c20dd06d03561a40cf066032018a0c205f02ee16f0b385802b61530a7051827a13909a04b024a11d08b844421610407f03d41dc0e807083681a80d1066031c1860be05d02dc16a0b205682a41480a004e826c130096048022810407e03c81cc0da06702f816c0aa051025811407c03801980bc054026011808403c01c00b804c01c00a0038014004000⟩ ⟨9, 0xd8d5daac15e99c900acf636853e8c2c4db4c9f462006d096330b3e9ac60da0cd969e853f9f4d630b136dee7d183f1b49daab2cfa6b18589b455429f49e30cd4b1b48b629f461386d066c6aec15ea40ce48055661ec6549b4c00cc5d6de4c658a81186011d3200f2501804612d96aa7cb1461b76ed560aed72a74c19c7a0abd3497ab34a9b8c80ad969f2b47a14fe6b1858dee8f3e8c1f89d8c9f4b2306d065e66120832c9489534897635760af520482202b3d8da14f9628c36d327d004a230da12abbb582bd481a4ce1bd5656cb479ac61622acad1e85278c3352c45cad8a8f184e03365429fcfa6f3558a51186dbdcf9187e3693a7d198c270da0c76b7982903499c96280dc820cfb7a2c948250559ec8c02e1482c0801459d8c024858111b69a84f2451305b3d95c6d1e851858e5699478c4002595c66168f358c0336aa438990c23b16daaa94158a30c023b5234de6c300b84753632a51a2306683350f632c447a4adb19628c11ec6aed560af49044056aacb3e9ac61628c36d0a7d278d335186d22d8a7c9c461b4199164319526d118322d127330092430f85810bb5ca9d20781e8d4501b7537544903519c6a280dde97ab34a9b8c82d055820af3421bcd96095c5d084e8a3add2a8441388616ac3e5ccc05095093afb6348c23bc5d5274f2632c54060a64e98ca0379b0c1b66c3556c9d2203c14eb54114841c6c3557c672b03c14df5828522662491864dd5cabd206a220d4501b6daa08a320e52a42b64e99c360f055c65cd45a2a142910b6973795a3c60759fcadee8f18276cb46b1452133f7b452109d95c6d1e8d1858ebb434a86b69a43dd066b22c65888f3f7b63138476697350a83e1a0782c08d96568f429fcde6ab14a232610668ac94895348b44b7ba3cf9187e276327d2c461b41954a0b3962653008e806f36194c02e11b6188b9539e0d2441e86ea53a93b34c045cdd167d18368eb459288348c8611d8b44bac7b2cd2a4b12c5e19086726c9d9184c220ace4b22c75b2d54fa30b136dee7d278c1b49d7a5eaccdc2d1582b1b8782ac5188a4261200f34a210258cc2a29080c95c5d1484276b20ccf4b9ac6a0f02d76470c6703219088220c055776b057a69198a1d4dd6c304d4671a8cc51aacad968f358c2c51995b1d1e852766a308b95b151d388c065ee447e30138473b913fd1a6d3008c196185b7d80b85812486160455616e9270cb43966d3499ec7308f46a2d12dc65d0b6a2d142912a0cb231d64319520cdbb0576b953a6120671e82b666a338d4280a893dd7e160969ad76aa951e74601d67a89428fc61626dcad3289428c1bcd995c2d1e6b198c033683d1e02b34c658a8100601508f659198c15629645212d76aa951e7528300ea20cc4b98482391a8b6d31187994c0240651a7d1f8c2c4db44a14fa306f369b05d3e8ca71186d0637982b94812c6a281006dbab951240d43514074378badd258cb146194474c914018c23095bd7e741b05824ed6f3052069259105017c3d823f0558a1321067dbd1643505619f8881f0c82d1c8333cc858288d41585b0465080c8b45624ec2490c2dac833d0dc3b1a852190579a10de6c76b798269258cc514b75375b0c1350d46628bfc35b43d158974954793298cb15008e26d8609f08235198a33d95c6d1e84b146419f6f4590ac4b95a651e00944604b0cfc1f0c82c08cae330b479aa3019b581348c8611d8ac4bb41e8f04ba5cde568e8c1d67f2b7ba3a309d576c3057a901408036dc50a08cc54248c84d54a0ac518653008d1a6f36194c02e11d7170ac3a0f864260b54e80c65488c18e66a32d74a149998a84985b2d6e6f331506d79afcc24106692c9489512d8e853e66a30fc45b8d925cd4602d0681e0b022cf616fb0170b02490c3c08c05c98049135beaae92709b4147683298cb111dc6df2e6a2d142912a0c84d106631d2e782089590c654a34460cac4a580b8441242db3351103614055e9a4cf5eaccdc35d1d96c11d82ac5099fb1d820acd42115b0d55f2741f62b0271080c94c6d84a14899892321369ad76aa398074238ac2dd245210782d5ea6c1528841d4199e6b349906a0f02d7691238283176b93c0f46a33144962cdf3312464ea6e9a8ce641a8cc5155749386832d2552a53a8eac731529d3ccde6c89b9d727c208d46628c9c721acf2c1446b8aa9d499c0cd8b79824b05622a2c024ec1f0c135052cef75f849ecbd59ec1aabe4e83eef666a0f9f2e65d2e1425424c2deeb7379535f926933cc23bd753d9897309069461280881b9dc897c8a2310e32592a84414192b9545e1105273617ca7481a4ce581a8a437819547635098441475066eb3d2a7f1d894152f9546a1105669175d4a86b695c3dd752a1ad1591fd88b9538f47228ccae0d0491c05986b9539a46e3506c74e065300e8610237184762f16e49c6d2521c8c23b12e368d3e58a30db3e80230da2e096327c9c461b4193e8ba6d186d2766e8b3e461b4757b9f49d186d272ed72903c0f46a280d85e4adf65a84cc4923059d4dd5ca40d4441a8a0361774b6d96c0541146416c9c35f6f4590d642b64e9106a0f0560ce26e308ec5a25cae168f358ca301995a3cae2e4e8b300a849218c83e16046571f479c2307595a3c011c12abb057a90338d450200db7544903519c6a280e86f33295c2a146a1248982d49a3c89feef63234ca60118332b47a250a306f360bb2b478cc61380ccde568f458c0e9f4bd5ca88d2351408186b953a8924691a86c1b9abf319626511dee4ec62708f2359632a4199162a80ea18d96ab2b478c2c72b7ba3c9e304ecae328f184e0332b478c45d364ed46571f478c0eb2b478c4005c12cae3a8f368c0332b479a46208026aae56a7a318d4501b98482210668ac8dc35055ee5e8a4213aeb258a9274f65a3d0a7f358c2c4553090419a2b24a8b456250550a7d1866a58fc45b34ba24d4602687c160458a7d2c8c1b4193e95c6a2e6d27649c6d239184762b12e97373e8c1b4759fbdcfa306d274421ada571847a3516c41f6b25318422d55ca9cf841200d4501b892dd346f1b09b6591a44c6110558a5af74897caa1105276b56c9d339901e0ab8cba16d4602d13432136b56a983d18c158c96229080c892e950a350a4ccc490b2d52087318d4501b8530168a8448c84c166aaed7269220f472286c35572a73e104803514439acd45c1ec7c16a835daab9348fc518da34fa30b136e327d184e1b4193e8c45d366d276a31f3e8c1b4753e8c400da2e0963a7d368c1b4193e9a462086d0166a66c658a81186011c421ad1591fce46115896f72f63138479994ae142742a1244c16c9bd99ebc4b984976b9433994c6329807423c9441c6d239184762593429ccb450951b0d55aa1cd2631455dfcc15e8cc1565a3d0a7f379ac61628c984823d0668b3d64951689415429f4699a8c3f1b48b669746da89a1f0d02c0896c6da6b8541148608d35aed568670ead8e369190762dcfe76d568669169f1066324dc61208b73b91b4da0480cb0c95beb82490c11a5cdcf9186d1d67ef73e461b49da1883698e611e8d45a2b12e92b6c6588a8470d7dbd1642b12c01e6c61184b155963033136a67314315776b057a0ac4592ace6602e092431368ecb0c844159cb1cfd8e190882b399a45b143210ce4e032b0d465a8526662a125b0c360a48d2672206c1b1b5f8d82591be5d140601d68ad91069190c23b16896ed618ab01604921899d0e6602a1123e13059cac0542210c4e1305a0ccc4a9b8c8411c89414d86aaed7278349107a2892c39a8b8509248cea6eb61aa6a32110510e85ba5b6d45c117431e86b687a3516e81a0ce65319639f66b298c4573b61aab93e104802897439ccd66a2e07d1b8742da6b83c91590c654a94460ccf50a6f1f58a30db067a2c9485a1282b2b4ca14dd186f3661980b42e8c82c08b2448b8520b00a38a432160a225056167d358ca30da0c479c0da65300ea2d126012486320f85811821e8f014dd57a89206a338d4501baaaa1424e0e66b2333632c4471086b4564a63f9846a2db8b5170b45428d42913d85a1cd35c1e4d0450b566451d631dc19608fc760ab14f212c1054ca39086f364857c672b06c1e0a8e190b0511a8ac15608ca71080cb045d36842731172a7511e07a351406f33296fae0cc490b3e186b9511a46a1b06d3a02a046194c03aa9532450050194c0125b29d20692c0d4521b5aa40bc280d81e28e92710c6816a5b79824b1a8cc5020a5b74d435198a03a1badb1962ad1508d7c9d4806c1eed3492c944414561f2c051a84e8490b3dd7e740b049b0d55f1a4b0441486c2ed86a9a47e1a0b81ddade60a892069258a036ea6eb61aac1511a8501bbfb69a4cf639847a25c5d52933a913196265305b5f6f463ac84b4c9d4898c6f36194c15c659547c326c3052069298fc501a55170a802b6c719e6e32160a225c554d8c600662644c53298030ed6f304960ac455980b82a1248632133e1b0c135051eeb73795068267b2cd2a69258971b87a44220ab146419e8b22d0ac4b4884401e6940952a42b64e9101e0ac339980b42e8c84d216aad4bc53056330b48844159c0ca44ae2f0867139f4e76c35582bd348a040cb5d28526662a1242cd861b057292349106a1b06add5091379986c165e298c24b18e0e04d232184762d12b9db0d55b1a4c858220a606b41385ab4cf359845a0f02d68d463308b44a22c10f47825c2606130882b38755f83375a4cf4a9fc7625c258ec12f844159ccd22ba1ccc0448f84c1e0b591cac0431384c1e0b419a4cc4a9b8823912d820e850658208844180aaeed6ab057a69220a300dc6a301424975375b0d5609a88828b7ba5b6d465b008b7f6d3499ec9638f6fcd0673298cb171b45652766b298c4573b61aac13e104802897399acd4600fa36d365b00f2458833192c73c1061ec8632a4190f62a80ea185dae4f03d054a574b824be1726a3205224f75b9bef4b325de1637971ac9aab64e9901f77b8b51697696b4c8b1b73308cc491c5b57abc308c6f97487a80c03ab64c22064308ec5b7bb9cbcc04e73af8ce581a8cc536e733807c3273b5d0e3f1a8a2e73b8ebfcc00c9d4e63a5f22dd62ab024c51504e0e44d4e411a82e06b40b0256aa72f0280edd57a40d467220d4501bcb3698eae308f46a2599b419cca632c5a2cf63ac94c7f308965f2266b298c4589ae54e903e1046a1bb8b0168a850a44f616a835572b5318d4501ba7aed72a7338f415323519c6a14052f566952d82b1ab14f2290900472290812c627114840645d368a4213988b93c1107a351406c2f296fb092266248c9f0c35c9a488350d85c1af65eaf1487230d3a02a032980742a11bd1a4a44b9c4c23ba640140653008c254b5f240b0351486c2ef1509cc7c16a95268f227fbbcca60063b99e61280941b499147594602f914435ea6c1532841d419e86e348ec6a2b0a5329105421bcd920831ac6a2b07816bb4891a301948844110602abb057a35198a040dd3519c6a33140743755601d09c3419072a93a632c55a6d11c4d827c208d4661b0bb0168ac2e8c82cb52f14c6628602a946742e0982c026f3049620056568d1f8c2c4db95a3d0a6e8c379b05d95a3c65388c066568f174da309cb6539a4b035198a56a5e1a8cc50078b455d8542490c2d1485ba49d9bcad1e8a8c1d656f74793a309d95c751e6c8c066568f3482230055760af572901a8a0401b6eae5206a220d4501d0dc35b4811e8ac4b5ba0b19628c11c35f6b2390ac2300630b8461260a40a63f1a8a03417acd018ca911831f4bd5c9a4883514080361761ae52469220d4361706e698cb150231006011b84f041acb18fa773688c1965a3d0a7f379aac5288cbccc22106591a45a25a14f99a96461f88b719735180b42a0d03c16043556a983d18e5b1b69ae08a430f02221066625d2a7820896c53e96230da0c9f4ae2e8c3693b330b732e0923873b0cd2671b8d41b935e1849631be4f5408c329807423c94c22064308ec5b7b631f8fa4e11b9d6c69339606a3314c29cce05a2d50e631a8cc513b7fbc99cc6469f4ca6011830d463308d45a229ca34da5f2288d8898338f473616fb0170b02a124861e042bcce471a8371f3e9c230da3a9f4011c6d0963a7d36461b4193e9a411186d015c98082248c84cdd6c240d444140743755509d09c1c6d33d8e81308f44b4799b4194c658a3046d167b1d647f391844b2f913358c4511c4dced86ab05207c208a03771b7b0168a13d9d064166c3556a7a3498c36cc63a5cf06e20896451d64318ee0c91314ea650c56180b8441247016992e4d4441a86c280aafaf566952d8d6cb6098c760ab14257e6120833459eb24a9b86b6397caa0acd4211642be2b110360f0559a5cd4440f82cd76aa60f43fb24b636d35c2208a430f05a0ccc4ba54f06e208d6c52c95210192b9545d084e6c31120783499c883d0dca584a1489a0cc4913059f0d8619a4880d7bafca812b6bd99ebd5e25cc36ba3ca0ca601d08ed8e369190762593c459a8d329808a2373b61aabe349608829b7499cca12a0f9aed5439a47e28873950c54274419861208e44b6946a30c02411830c2501a8881b0f2f914462162260f0671ed864ab84412486167519cc84706c55d245210d03c16af4920a841d419e86e3499076350a4aa0af3421bcd83e138642d208333cd6691a83c0b5d9548d9c0c954220883012ed723d1c8cc51166fac0cc49193755e6a338d46628aaaa09c34190723d0d6d2b87a3516d52a53a8eac55b1e86bed64a608d4a74a5471bcd9135ca9cf8411a8cc50b85a2b1505d190596aab2f0d466288e2994858288d6a75254a95180c3b1a8bcfe6f304960aa8b013e497eb05246a0a2fd3436092f566317dac85efd5f275200f7e1547c324c240a63f0d3b544692592850f95d2e150a3509242cf86c30d44691a835eed95baa146a137859ecbc53290c24b80bd5408c300ea04f4692912e611dc01e6f25018024d86aad94ea2349606a2981bc568a350859b0d55aa9cd25e03b2d46180a819e06107839fef277b38c00c7733d926128035e4ce6517c8a217d3b57a98223b0924621ba9b04722035d6e922908f83d1e39074e36e8edc44e73b60824005ba1cce01f39dae871f829cadf43139c2411c9a8bc015dae5203d1c8a0370e6a2e160a124919bad55cabcd4441a8a1b6d454114390d6d2b8dc611e8d45b5b632c55a8c11d69f6b23918423006323846126aae4f841200d4501b0bd7158661f0c82cab53a407e351406970aa5428cb816015658ca952a3018c552a80ea18abb057a200555980b84f9244cc1491a8361459a54963112c7e190882b39629e864220a99471bcd9215b274ce350d83c14b548178a61b05470c858288ac4b1986421388c061a8c64d8bc32109b46139f4bd511a4ce3514082b0a149998921661a9d44923499c6a1b06afd2274330d82c128ea3ce065300e91c8d379b0ca605f240ce581a8a4361746a30c460120311a8c2f91446218b300a849218c84c1f8a3009c1e0e42611054ca59188b1d419ba953f8ec5625054220acd4b228fc4589b9cc84105c2980b4448c84c1e0b39d6a8731829cac0431509c260f05a0ccc4a9b882391589415074521419044521106026f361aac13492c50206e35196c050a0892dd6c355446a1407436db6a300e8450e3699ec963a047ad0673298cb1403459ec963ac8fe7266b298c7e3e915b0d5609f082401406c2ed66a32d807b1f059aed53d1a47e2869b2d8079341142ccc64b1cf0723710590c63e9dcda0c3b03408c53e9d4ca185dae47a39052e970491c2e4d4371a8516e6f1b0d1665b25ac4b2b22d0bd6c561a8cc1eb42e95464b52f14c90332e150a4022c15ca24f061409a0d271318869338f47228611d0cc491c0598669338dc6a1b0b8357e361a0497abc39184627036994c03a181c4dc611d8bc5a6f36194c02e162f8ce581a8cc521b0b9cc7c270b0fc6a280d05c0e260c0540c6b308b4560f02988c02c15090186a319845a2b12888be45160a84621259289044101248c430f91c881d0d8348a420f0707a3c058e8263b0a0442410209003617058f83216048fc34170501c3015040181e0e02830060d020040400⟩ ⟨10, 0xaba6a56e5492b119fb1008f0f08603a6e011d6002430e81f0d3d7001560392b0c55f0b3b70a085ec1debd1d6b7aba6a56e541de5a2a119989789f97608d720857192ab855eb795e5656e54c4a4d5364b2430281f013d700156031de011d60023a05308eeaba6a56e5492b119fb1008f0f086035766a56e6992afa55ef93b6f8086111de1b1d6132430e81f0d3d700156031debd1d6b7a366a56e6923a7c230241fc7e1f410a0a1855e172c5d42bc4b92aef9faee08eed08625a6ece1d6cd8a174160244b05b23c5a15c56154541dd1b46919c0ecc55ecbadab5a2eb4aba6a56e5492b0c55f0b3b70a085ec1debd1d6b71de5a2a1190ea9a0e0e58b6568aea64c6cf83153c264d5364b6b1ab154eb1bcd91b8d83d708254cba0b0761706521473bd4698a8ca2edda2688156dc63a472ee46548cc0c0cb63ada2ecba27934348d14c5304bc33334cc0c0cb22c8a2248821dd88d1b652e14526133d6121561192b0555e2e3d63115630242ca23e0fc1264a864bc0ecc55ecb3d52915528491d875dd62430281f0163e05308ee3d700156031de011d6004b05b23c5a15c56154546f22c56d5a3025e0859b52eb8526b7521f83bd465f64d5364b1bd021b9010a8f3bfcf192ab855eb73d5ed155ecbfa4d930ba92afd9fafc08e7b08625a6dd21d5d11bcd91b8d803ee10353a6a2230262200d0200501bee6a622694c6cf33af092afa55ef93b6f8086111de1b1d6133d6411564002e3e11e3c27934690d13d61625615a8a6498e4b78dd8785b61de5a2a11995e5656e542682643d8108dcc0c1cbaedc85266092a9e9fa9d15e9c15625a6ece1d6cd53d4e5354c4b1fb82e0a242f7b12f6aedc852660379c0372d502eb98f4462429523e9415ef5155ec1debd1d6b7a48d73fcd54c5308303398ab5a2eb408eb3084be08e160c0cbbd26a56e69929b1bcdaf63e7c232f249086bb0841eef11e505a6dd21d5d15661855e17521ae095ad6b226156256266a622694c6cf33af053e6498cba98a8ca2edd66a1f2254c92aef9faee63e7c2302408eed0862549086bb084a6ece1d6cd521745cc2453d4e5354c52e14526133d612156119d8d7358d53f934348d14b05b23c5a15c561545449197489961dd1b46919352eb19eea942e92561523ac6308ee3b6040860321dd8809d6279340e0d1a0ae855ec73d6162561598a6155e6078dd8785b62b4ac1e4781dd1b469196e2e7739cd4442643d81b9a4d5ee4b92ae555ee43b6e30863063ada2ecba1de2f1d62e741cf739cdaedc8525c754ae20c02f52db16c1af03ee10353a59a2302622b8256b7ea66e2c855ec74c6cf831b33d46125460b7a8ca2edda2688156dc669996614c1ee871e6dba6ca9a1a85a126aa0e54a09cf739cda002643d8108dcc0c1cb72a4d5ee4b63ada2ecba2e5d8b65d661ed8616d79424f255cbb59473bd46379c0372d51cdbf1c5be580400043f1ddd21d5d11bcd91b8d85c0523de8e0a9dd3c9db09e6c3bcee3b4ec084eb4b8ca4b41cb50c3309461b6d3b4ad17fc9d7f89b7f46418c621705b0a05ab4026160248a1473bd46241ee23dea08ded085ec1debd1d6b71bde91b9e852eb8526b73d5ed155ec8b6568aea66e1b755db64c6cf83153336650c0cb63e8a231ad22c8a224881642616024a6ece1d6cd1be0e1ba0d0ea9a0e0e50aaca0a20f08e1208611400d73fcd54c53083033a965373a525996511cc515e1c156111de1b1d61352e14526134003d3fc6a194643e86298acc55ecb3d529155281de5a2a119966581b91692a1455e133d612156111de1b1d6131be0e1ba0d0aaca0a20f08e120861102e100260f00e0e0060d655e07d070239da309463d6c2154ebb26c855ec72420881e0623ac6308ee3b60408603491d82ddd61de011d6001bde91b9e88a1473bd4652eb8526b73d5ed155ec4b8ca4b41c6788d2302449d26494ba9409625460242c5b12c33d6c21562563a472ee4678dd8785d65a9e0388b21ddd21d5d1352c1272c0654e37d0703a0e739aa91b4a11ada6afd262ecba2e69875ebe2d4b42cc70241ee23dea1debd1d6b71bde91b9e80a9ee0a1ea08ded085ec02deb025ea00de9005e84b1fb82e0a310c3309463d5f6156b2a965373a525f5c95ed4c5e5c852660165473bd463a1c2af1415a8e377c70454d7450d52420881e06239da308ee3b60408603491d875dd6755d42bc10aedc8525c7521473bd463b5c6086ba379c03700c02eb98f4466e1b755db652eb8526b73d5ed155eca8a6498cbaadab5a2eb463e8a2302408eb3086b2a6ca9a1a85ac6b01baafaba6aab654a0a816165292aac55eab3b6aa085091dd041d5033f8fd19cfb556726090e08e160c215171fb3c9fa521f83bd468ed348e8d1510e750aa91bea83813c37aa73700c6f25656ea6a95b755db6342a43395399aa30c215a8a64a86a098a6155e603025e0859b2f5262ecba2e69f75dd6a5dd42be421dd1b4691992a9e9fa9d23a7c2302415e9c1562521c869e9cd1fc7e1f47c1ed061e505a6e011d6001705b0a05a0ea9a0e0e50b82d0b02b4c5304bc333d5a1254cb4b29982e0a678c33094621e988d156a5e962bcae1dca92a0a72429523e9415e931563022d8d2258c1ed061e5051de2f1d62e1bcd91b8d88b62c8ae2a6e2538a652195833e9815e5785dd7608d72084be3e1f53dd6d65569650143d46125460a48d7a44d54c5a3831a24b12b23d2a6398d2ed8c6255c6215aa0a906168f08dcc0c17e5c0527128e2d41662814a366a56e69342673395353e6498e4b98a8ca2ca763e8a231ada2688154be49086488842d51f6281400c7e4747c1ee871e5059e4a9a1a85294a41b8a3a126aa0e54a0a8161652a002643d8125e4f255cb5f64d5364b92a7f9fa7d23a7c2302408e7b0862522c8a2248821c869e9cd4208241c809e6781d6771bd021b9019da753583b3527419e73556723e86225e71254cb4345e1742b52026160245c2707126f5b04f8d44e03c4a034491144410c420b82d0b02b0a9dd9ba6d09e6c3bcee3b4ec0862506ce7508e51bce1380df37a6b3700c02cdb024da00cd9004d85766a56e6961e6855db6342673395399a650c21553e6498e4b98a6155e6097e48309463025e0859b2f65d2ecba2e65c2ddd62c5d42bc4b2b4ac2ae5b1de5a2a119966581b91695e56956546e2538a6529442643d819424f255cb93a4d9324b9294a55c74926483094663a472ee4678dd8915d6911d490e427fc687f86617c5e175fc171fb3c9fa7e5f87dd463d6411564014c52145c3511c2509418fd3f4f87002e3e8f63c6f55f0055e8eda58e9e53d5a1254cb8e6388dc2b5b2368d4184216941c144c5304bc334b8ca4b41c320c7318c5310c3308c1300bf084be49d994954c21de28d156655e07d070288a12809f2689926062778932481c2423323e3208e31086301de2f1d62e1bcd91b8d88b62c8ae2a6e1cf8a5cd195833e9817297c5ed7a5e5785dd768a1745cc2408d72085713e0523dc5006c4f89c4e59965590c501d621c5615815f004a352db15ddaf521ae094246b2261562503e240353a6a2230262200d0200501884d7880d54c5a3831a23d5a1254604b1a023d9f66a1f6614c21d9721521654826508000e1e4744b648d7645132410c23e1d15e1c156111de1b1d6131be0e1ba0d869f58656d65569650145661855e173d6162561552e14526133d6121561102e100260f00e0e0060d400d73fcd54c530830330b8ca3241c4b12b23d2a3108d2302408d29085281351f054141dd1b469194003d3fc6a194643e8624b1fb82e0a2b6092ad051dca92a0a72420881e0663e05309463b6040860321dd8809d65a9e077cb2755d42bc102b5d31e4781de011d6001bde91b9e87fc9d7f89b7f46418c624345e175fc171fb3c9fa7e5f87dd463d5f6154be14df51456d3a1c239941654e37d07002d6511cc5115f310dbe104400043f7c86c1ac6a279340e0d17c5f07bda20a9ee0a1ea08ded085ec02deb025ea00de9005e83f9e7799e5340cf338333d5a1254cb0b8ca3241c4b0c7318c5310c3308c1300bf084be2f5e42ed4c78de2785565a9e077cb22b4ac1e4781dca92a0a7294a41b8a327868270662691026062778932481c241dd771db239da309d93b4ec084eb22d8d2258c2e5d875dd62d4b42ccb2755d42bc7c2b5d31e4781ddd21d5d11bcd91b8d86f1bb56d5a741cf739cd555836098108dcc0c1cb729c95354c5e5c8525c7521473bd463b5c6084545c1c5711c3511c2705412d53f2cc701bd3d3813c379c03700c02c4811c461cdbf1c5be6f4400043f6f1bb6e9b96e1b755db66d5b40d1b30c9b20c02f52db16c1af521ae095ad6b1ab154eb06daa0644e03da90353a6a0db024da00cd9004d81b4a169da6279a5691414c5a34bda23d5a1254604b8ca4b41c4b1a023d9f6788d230246759c1559b669996614c21d972159665482650801ed061e5931dd1b469194e5694dc14648d7645133f9903f0664451043d0e08c610c06017c931749163c8d230246398d2ed8c490864888462d1f628806255c6215a61d866158455583609816017f2557e5f57c5ed7a5e5785dd765d5745cc2408d72085715c16f5b96d5b04f5ac4e5a969204145a04c59c4b03c0e0340c599655916301d621c5615815f0055e5755c56d5a5655855d56555540d153549510c15053d4e5354c52d4a52474521473bd463d4221542007d453a41c51143509415013f4f8701bd3d3813c3793b3713a4e5384dc041b4a14d8d54d5344cd324c5304bc33334cc0c0cb4b8ca4b41c4b12b23d2a3108d2302408d290852849d26494ba49123489214811f0548000d1e4751c1dd1b46919461171b916454d7451133f9123f09b4451043d0e43493174912410c23d0b15d0a1550922c8a224884208241c801ed061e5051dd041d503114e310c701bd021b9014003d3fc6a3f8fd3f0fb194643e86208cf90c0cb1705b0a05a15c56154543e0523dc5002c4811c46104400043f0e8f60e0e53d4f42542f0a8f33c8f109cf03bcee3b4ec084eb07cea3a42b3a0e7398e5390e3388701bce1380df378dd3700c02cdb024da00cd9004d80f8d7358d5350d3348d1340cf33833334cc0c0cb0b8ca3241c320c7318c5310c3308c1300bf084be2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa1dca92a0a701ca601414294a41b8a3288a12809f2789d2709b268992606225c962546025093248912402923c082388d2302422c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc021b8001b46c1ac6a1a46819c661946418c6208c610c06017c5e1742b1705b0a05a164261602415c561545414c521445006c4f0644e134160541404c4c0444b03c4a0344902c4811c461144410c42104400043f0f83d0f03b0e8390e0370d8350d0330c8310c02f0b82d0b02b0a8290a00809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400⟩)
    [[], [true]] (by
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
      all_goals apply Piece.halve
      all_goals apply Piece.halve
      all_goals as_aux_lemma => decide +kernel)

-- (n, i): (~(Eu (((i<=u) & (u<i+n)) & (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0])))))))
def m11 := table 2 0x1 ⟨1, 0xfa⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m11_spec : m11.Recognizes (fun v => (¬ (∃ x_u : Nat, (((v 1 ≤ x_u) ∧ (x_u < v 1 + v 0)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = x_u + v 0) ∧ (wordH8.get (x_u) = wordH8.get (x_aux0))))))))) :=
  m10_spec.compl.transfer m11
    (pairCover 2 2 ⟨1, 0x2⟩ ⟨1, 0x2⟩ ⟨1, 0xfa⟩) (by decide +kernel)

-- (n, i): ((1<=n) & (~(Eu (((i<=u) & (u<i+n)) & (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0]))))))))
def m12 := constant 2 false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m12_spec : m12.Recognizes (fun v => ((1 ≤ v 0) ∧ (¬ (∃ x_u : Nat, (((v 1 ≤ x_u) ∧ (x_u < v 1 + v 0)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = x_u + v 0) ∧ (wordH8.get (x_u) = wordH8.get (x_aux0)))))))))) :=
  ((m0_spec.reindex (m := 2) (@Fin.cases 0 (fun _ => Fin 2) 0 (Fin.elim0))).inter m11_spec).transfer m12
    (tripleCover 2 2 ⟨1, 0x2⟩ ⟨1, 0x2⟩ ⟨0, 0x0⟩ ⟨1, 0xfa⟩) (by decide +kernel)

-- (i): (En ((1<=n) & (~(Eu (((i<=u) & (u<i+n)) & (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0])))))))))
def m13 := constant 1 false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m13_spec : m13.Recognizes (fun v => (∃ x_n : Nat, ((1 ≤ x_n) ∧ (¬ (∃ x_u : Nat, (((v 0 ≤ x_u) ∧ (x_u < v 0 + x_n)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = x_u + x_n) ∧ (wordH8.get (x_u) = wordH8.get (x_aux0))))))))))) :=
  m12_spec.project m13
    (pairCover 2 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩)
    (lowerCover 1 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩)
    [] (by decide +kernel) (by decide +kernel)

-- (): (Ei (En ((1<=n) & (~(Eu (((i<=u) & (u<i+n)) & (~(Eaux0 ((aux0=u+n) & (H8[u]=H8[aux0]))))))))))
def m14 := constant 0 false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m14_spec : m14.Recognizes (fun _ => (∃ x_i : Nat, (∃ x_n : Nat, ((1 ≤ x_n) ∧ (¬ (∃ x_u : Nat, (((x_i ≤ x_u) ∧ (x_u < x_i + x_n)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = x_u + x_n) ∧ (wordH8.get (x_u) = wordH8.get (x_aux0)))))))))))) :=
  m13_spec.project m14
    (pairCover 1 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩)
    (lowerCover 0 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩)
    [] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem result : ¬ (∃ x_i : Nat, (∃ x_n : Nat, ((1 ≤ x_n) ∧ (¬ (∃ x_u : Nat, (((x_i ≤ x_u) ∧ (x_u < x_i + x_n)) ∧ (¬ (∃ x_aux0 : Nat, ((x_aux0 = x_u + x_n) ∧ (wordH8.get (x_u) = wordH8.get (x_aux0))))))))))) :=
  ofFalse m14_spec (Fin.elim0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem query :
    ¬ (∃ i : Nat, ∃ n : Nat, n ≥ 1 ∧ (∀ u : Nat, u ≥ i ∧ u < i + n → wordH8.get (u) = wordH8.get (u + n))) := by
  walnut_query result

end Examples.Claim0

-- Examples.UseClaim0
/-!
# Using the generated theorem

Specializing the square test to blocks of length one rules out identical
adjacent letters. The proof below needs only the public theorem `query`.
-/

namespace Examples.UseClaim0

open Examples.Claim0

theorem adjacent (i : Nat) : wordH8.get i ≠ wordH8.get (i+1) := by
  intro h
  apply query
  refine ⟨i, 1, by decide, ?_⟩
  intro u hu
  rwa [show u = i by omega]

end Examples.UseClaim0

#check Examples.Claim0.query
#print axioms Examples.Claim0.query
