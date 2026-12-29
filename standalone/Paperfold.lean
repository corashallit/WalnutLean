import Std

-- The two P.txt conventions for the regular paperfolding word.
-- Old: https://cs.uwaterloo.ca/~shallit/Papers/P.txt
-- P:   Walnut at 88536d2, Word Automata Library/P.txt
-- Read the last namespace (Examples.Paperfold) for the application.
-- https://github.com/corashallit/WalnutLean/blob/main/docs/Indexing.md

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

-- Examples.PaperfoldData
-- Generated by WalnutLean. The proof obligations are checked by the Lean kernel.
-- Query: An ((Old[n+1]=@0 & P[n]=@0) | (Old[n+1]=@1 & P[n]=@1))
namespace Examples.PaperfoldData
open WalnutLean


def wordOld : Binary where
  start := 0
  step q b := Packed.get ⟨2, 0x7b84⟩ (2*q+b)
  output := Packed.get ⟨1, 0xc⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordOld_padded : wordOld.Padded := by rfl

def wordP : Binary where
  start := 0
  step q b := Packed.get ⟨2, 0xec64⟩ (2*q+b)
  output := Packed.get ⟨1, 0xc⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem wordP_padded : wordP.Padded := by rfl

-- (aux0, n): (aux0=n+1)
def m0 := table 2 0x2 ⟨2, 0xaa9a24⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m0_spec : m0.Recognizes (fun v => (v 0 = v 1 + 1)) :=
  by
  have h := (Linear.recognizes (n := 2) .eq [(0, 1), (1, -1)] (-1)).transfer m0
    (pairCover 2 9 ⟨4, 0x81276354⟩ ⟨2, 0x2aaa4⟩ ⟨4, 0x888877778888886877777477562531430210⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (aux0): (Old[aux0]=@0)
def m1 := table 1 0x3 ⟨2, 0x7b84⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m1_spec : m1.Recognizes (fun v => (wordOld.get (v 0) = 0)) :=
  (Binary.letter_eq (n := 1) wordOld_padded 0 0).transfer m1
    (pairCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0x7b84⟩) (by decide +kernel)

-- (aux0, n): ((aux0=n+1) & (Old[aux0]=@0))
def m2 := table 2 0x2 ⟨2, 0xffbcdfb4⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m2_spec : m2.Recognizes (fun v => ((v 0 = v 1 + 1) ∧ (wordOld.get (v 0) = 0))) :=
  (m0_spec.inter (m1_spec.reindex (m := 2) (@Fin.cases 0 (fun _ => Fin 2) 0 (Fin.elim0)))).transfer m2
    (tripleCover 2 12 ⟨2, 0x186624⟩ ⟨2, 0xfe9244⟩ ⟨2, 0x3ef7b4⟩ ⟨4, 0x391b6a696969897b4a494242656249498270626245423210⟩) (by decide +kernel)

-- (n): (Eaux0 ((aux0=n+1) & (Old[aux0]=@0)))
def m3 := table 1 0x3 ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m3_spec : m3.Recognizes (fun v => (∃ x_aux0 : Nat, ((x_aux0 = v 0 + 1) ∧ (wordOld.get (x_aux0) = 0)))) :=
  m2_spec.project m3
    (pairCover 2 10 ⟨2, 0xb37b4⟩ ⟨2, 0xfa450⟩ ⟨4, 0x9867886698108844256622443267226625443210⟩)
    (lowerCover 1 4 ⟨2, 0xe4⟩ ⟨3, 0x6b10⟩ ⟨2, 0x894⟩ ⟨2, 0xec64⟩)
    [[], [true]] (by decide +kernel) (by decide +kernel)

-- (n): (P[n]=@0)
def m4 := table 1 0x3 ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m4_spec : m4.Recognizes (fun v => (wordP.get (v 0) = 0)) :=
  (Binary.letter_eq (n := 1) wordP_padded 0 0).transfer m4
    (pairCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (n): ((Eaux0 ((aux0=n+1) & (Old[aux0]=@0))) & (P[n]=@0))
def m5 := table 1 0x3 ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m5_spec : m5.Recognizes (fun v => ((∃ x_aux0 : Nat, ((x_aux0 = v 0 + 1) ∧ (wordOld.get (x_aux0) = 0))) ∧ (wordP.get (v 0) = 0))) :=
  (m3_spec.inter m4_spec).transfer m5
    (tripleCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (n): (~((Eaux0 ((aux0=n+1) & (Old[aux0]=@0))) & (P[n]=@0)))
def m6 := table 1 0xc ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m6_spec : m6.Recognizes (fun v => (¬ ((∃ x_aux0 : Nat, ((x_aux0 = v 0 + 1) ∧ (wordOld.get (x_aux0) = 0))) ∧ (wordP.get (v 0) = 0)))) :=
  m5_spec.compl.transfer m6
    (pairCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (aux1, n): (aux1=n+1)
def m7 := table 2 0x2 ⟨2, 0xaa9a24⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m7_spec : m7.Recognizes (fun v => (v 0 = v 1 + 1)) :=
  by
  have h := (Linear.recognizes (n := 2) .eq [(0, 1), (1, -1)] (-1)).transfer m7
    (pairCover 2 9 ⟨4, 0x81276354⟩ ⟨2, 0x2aaa4⟩ ⟨4, 0x888877778888886877777477562531430210⟩) (by decide +kernel)
  intro w
  rw [h w]
  simp [Linear.test, Terms.dot] <;> omega

-- (aux1): (Old[aux1]=@1)
def m8 := table 1 0xc ⟨2, 0x7b84⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m8_spec : m8.Recognizes (fun v => (wordOld.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordOld_padded 0 1).transfer m8
    (pairCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0x7b84⟩) (by decide +kernel)

-- (aux1, n): ((aux1=n+1) & (Old[aux1]=@1))
def m9 := table 2 0x4 ⟨2, 0xffef787c⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m9_spec : m9.Recognizes (fun v => ((v 0 = v 1 + 1) ∧ (wordOld.get (v 0) = 1))) :=
  (m7_spec.inter (m8_spec.reindex (m := 2) (@Fin.cases 0 (fun _ => Fin 2) 0 (Fin.elim0)))).transfer m9
    (tripleCover 2 12 ⟨2, 0x186624⟩ ⟨2, 0xfe9244⟩ ⟨2, 0x2dbf7c⟩ ⟨4, 0x391b6a696969897b4a494242656249498270626245423210⟩) (by decide +kernel)

-- (n): (Eaux1 ((aux1=n+1) & (Old[aux1]=@1)))
def m10 := table 1 0xc ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m10_spec : m10.Recognizes (fun v => (∃ x_aux1 : Nat, ((x_aux1 = v 0 + 1) ∧ (wordOld.get (x_aux1) = 1)))) :=
  m9_spec.project m10
    (pairCover 2 10 ⟨2, 0x9e37c⟩ ⟨2, 0xfea50⟩ ⟨4, 0x7944876577447911871077113265224422113210⟩)
    (lowerCover 1 4 ⟨2, 0xe4⟩ ⟨3, 0x6888⟩ ⟨2, 0x984⟩ ⟨2, 0xec64⟩)
    [[]] (by decide +kernel) (by decide +kernel)

-- (n): (P[n]=@1)
def m11 := table 1 0xc ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m11_spec : m11.Recognizes (fun v => (wordP.get (v 0) = 1)) :=
  (Binary.letter_eq (n := 1) wordP_padded 0 1).transfer m11
    (pairCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (n): ((Eaux1 ((aux1=n+1) & (Old[aux1]=@1))) & (P[n]=@1))
def m12 := table 1 0xc ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m12_spec : m12.Recognizes (fun v => ((∃ x_aux1 : Nat, ((x_aux1 = v 0 + 1) ∧ (wordOld.get (x_aux1) = 1))) ∧ (wordP.get (v 0) = 1))) :=
  (m10_spec.inter m11_spec).transfer m12
    (tripleCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (n): (~((Eaux1 ((aux1=n+1) & (Old[aux1]=@1))) & (P[n]=@1)))
def m13 := table 1 0x3 ⟨2, 0xec64⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m13_spec : m13.Recognizes (fun v => (¬ ((∃ x_aux1 : Nat, ((x_aux1 = v 0 + 1) ∧ (wordOld.get (x_aux1) = 1))) ∧ (wordP.get (v 0) = 1)))) :=
  m12_spec.compl.transfer m13
    (pairCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (n): ((~((Eaux0 ((aux0=n+1) & (Old[aux0]=@0))) & (P[n]=@0))) & (~((Eaux1 ((aux1=n+1) & (Old[aux1]=@1))) & (P[n]=@1))))
def m14 := constant 1 false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m14_spec : m14.Recognizes (fun v => ((¬ ((∃ x_aux0 : Nat, ((x_aux0 = v 0 + 1) ∧ (wordOld.get (x_aux0) = 0))) ∧ (wordP.get (v 0) = 0))) ∧ (¬ ((∃ x_aux1 : Nat, ((x_aux1 = v 0 + 1) ∧ (wordOld.get (x_aux1) = 1))) ∧ (wordP.get (v 0) = 1))))) :=
  (m6_spec.inter m13_spec).transfer m14
    (tripleCover 1 4 ⟨2, 0xe4⟩ ⟨2, 0xe4⟩ ⟨0, 0x0⟩ ⟨2, 0xec64⟩) (by decide +kernel)

-- (): (En ((~((Eaux0 ((aux0=n+1) & (Old[aux0]=@0))) & (P[n]=@0))) & (~((Eaux1 ((aux1=n+1) & (Old[aux1]=@1))) & (P[n]=@1)))))
def m15 := constant 0 false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m15_spec : m15.Recognizes (fun _ => (∃ x_n : Nat, ((¬ ((∃ x_aux0 : Nat, ((x_aux0 = x_n + 1) ∧ (wordOld.get (x_aux0) = 0))) ∧ (wordP.get (x_n) = 0))) ∧ (¬ ((∃ x_aux1 : Nat, ((x_aux1 = x_n + 1) ∧ (wordOld.get (x_aux1) = 1))) ∧ (wordP.get (x_n) = 1)))))) :=
  m14_spec.project m15
    (pairCover 1 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩)
    (lowerCover 0 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩)
    [] (by decide +kernel) (by decide +kernel)

-- (): (~(En ((~((Eaux0 ((aux0=n+1) & (Old[aux0]=@0))) & (P[n]=@0))) & (~((Eaux1 ((aux1=n+1) & (Old[aux1]=@1))) & (P[n]=@1))))))
def m16 := constant 0 true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem m16_spec : m16.Recognizes (fun _ => (¬ (∃ x_n : Nat, ((¬ ((∃ x_aux0 : Nat, ((x_aux0 = x_n + 1) ∧ (wordOld.get (x_aux0) = 0))) ∧ (wordP.get (x_n) = 0))) ∧ (¬ ((∃ x_aux1 : Nat, ((x_aux1 = x_n + 1) ∧ (wordOld.get (x_aux1) = 1))) ∧ (wordP.get (x_n) = 1))))))) :=
  m15_spec.compl.transfer m16
    (pairCover 0 1 ⟨0, 0x0⟩ ⟨0, 0x0⟩ ⟨0, 0x0⟩) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem result : (¬ (∃ x_n : Nat, ((¬ ((∃ x_aux0 : Nat, ((x_aux0 = x_n + 1) ∧ (wordOld.get (x_aux0) = 0))) ∧ (wordP.get (x_n) = 0))) ∧ (¬ ((∃ x_aux1 : Nat, ((x_aux1 = x_n + 1) ∧ (wordOld.get (x_aux1) = 1))) ∧ (wordP.get (x_n) = 1)))))) :=
  ofTrue m16_spec (Fin.elim0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem query :
    ∀ n : Nat, wordOld.get (n + 1) = 0 ∧ wordP.get (n) = 0 ∨ wordOld.get (n + 1) = 1 ∧ wordP.get (n) = 1 := by
  walnut_query result

end Examples.PaperfoldData

-- Examples.Paperfold
/-!
# Two conventions for the regular paperfolding word

The two files are both called P.txt. The table linked from the published
examples has one extra leading zero. A positional statement must use
the corresponding start, even when it only compares equal factors.
-/

namespace Examples.Paperfold

open WalnutLean PaperfoldData

theorem align (n : Nat) : wordOld.get (n + 1) = wordP.get n := by
  rcases query n with h | h <;> exact h.1.trans h.2.symm

def SameBlock (a : Binary) (i j n : Nat) : Prop :=
  ∀ k : Nat, k < n → a.get (i+k) = a.get (j+k)

/-- An old call to factoreq(0,2,1) changes truth value in the new convention. -/
theorem differs : SameBlock wordOld 0 2 1 ∧ ¬ SameBlock wordP 0 2 1 := by
  constructor
  · intro k hk
    have : k = 0 := by omega
    subst k
    decide +kernel
  · exact fun h => (by decide +kernel : wordP.get 0 ≠ wordP.get 2) (h 0 (by decide))

theorem transfer (i j n : Nat) :
    SameBlock wordOld (i+1) (j+1) n ↔ SameBlock wordP i j n := by
  unfold SameBlock
  simp only [Nat.add_right_comm i 1, Nat.add_right_comm j 1, align]

/-- The current machine stores the last input bit in the low state bit. -/
private theorem invariant (n : Nat) :
    wordP.state n < 4 ∧ wordP.state n % 2 = n % 2 := by
  have step : ∀ q : Fin 4, ∀ b : Fin 2,
      wordP.step q b < 4 ∧ wordP.step q b % 2 = b.val := by decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n = 0
    · subst n
      rw [Binary.state_zero]
      decide +kernel
    rw [Binary.state, dif_neg e]
    exact step ⟨_, (ih (n/2) (by omega)).1⟩ ⟨_, Nat.mod_lt n (by decide)⟩

theorem even (n : Nat) : wordP.get (2*n) = n % 2 := by
  have lookup : ∀ q : Fin 4, wordP.output (wordP.step q 0) = q.val % 2 := by decide +kernel
  unfold Binary.get
  rw [show 2*n = 2*n+0 by rfl, Binary.state_append wordP_padded _ _ (by decide)]
  exact (lookup ⟨_, (invariant n).1⟩).trans (invariant n).2

theorem odd (n : Nat) : wordP.get (2*n+1) = wordP.get n := by
  have lookup : ∀ q : Fin 4, wordP.output (wordP.step q 1) = wordP.output q := by decide +kernel
  unfold Binary.get
  rw [Binary.state_append wordP_padded _ _ (by decide)]
  exact lookup ⟨_, (invariant n).1⟩

/-- With 0 read as +1 and 1 as -1, identify both tables with any sequence
    given by the usual recurrences. Only the values from index -1 on are used. -/
theorem signed (u : Int → Int) (init : u (-1) = 1)
    (he : ∀ n : Nat, u (2*n) = (-1 : Int)^n)
    (ho : ∀ n : Nat, u (2*n+1) = u n) :
    (∀ n : Nat, u n = (-1 : Int)^(wordP.get n)) ∧
    (∀ n : Nat, u (n-1 : Int) = (-1 : Int)^(wordOld.get n)) := by
  have h (n : Nat) : u n = (-1 : Int)^(wordP.get n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have split : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
      rcases split with a | a
      · rw [a, even, show (↑(2*(n/2) : Nat) : Int) = 2*↑(n/2) by omega, he]
        have pow (x : Nat) : (-1 : Int)^x = (-1 : Int)^(x%2) := by
          calc
            _ = (-1 : Int)^(x%2 + 2*(x/2)) := by rw [Nat.mod_add_div]
            _ = _ := by
              rw [Int.pow_add, Int.pow_mul, show (-1 : Int)^2 = 1 by decide,
                Int.one_pow, Int.mul_one]
        exact pow _
      · rw [a, odd, show (↑(2*(n/2)+1 : Nat) : Int) = 2*↑(n/2)+1 by omega, ho]
        exact ih _ (by omega)
  refine ⟨h, ?_⟩
  rintro (_ | n)
  · change u (-1) = _
    rw [init]
    decide +kernel
  · rw [align, show (↑(n+1) - 1 : Int) = ↑n by omega]
    exact h n

end Examples.Paperfold

#check Examples.Paperfold.align
#print axioms Examples.Paperfold.align

#check Examples.Paperfold.differs
#print axioms Examples.Paperfold.differs

#check Examples.Paperfold.transfer
#print axioms Examples.Paperfold.transfer

#check Examples.Paperfold.signed
#print axioms Examples.Paperfold.signed
