import WalnutLean.Digits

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
  (0 < g.size : Bool) && every g.size fun i =>
    ok (g.label i) && allCols n fun a =>
      let j := g.edge i a
      (j < g.size : Bool) && next (g.label i) a (g.label j)

theorem Cover.induct {g : Cover n S} {ok : S → Bool} {next : S → Col n → S → Bool}
    (checked : g.check ok next = true)
    (P : Word n → S → Prop)
    (init : P [] (g.label 0))
    (step : ∀ w s a t, P w s → next s a t = true → P (w ++ [a]) t)
    (w : Word n) : ∃ s, P w s ∧ ok s = true := by
  rw [Cover.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  have h : ∃ i, i < g.size ∧ P w (g.label i) := by
    induction w using snocInduction with
    | nil => exact ⟨0, checked.1, init⟩
    | snoc u a ih =>
      obtain ⟨i, hi, hp⟩ := ih
      have he := allCols_spec (Bool.and_eq_true_iff.mp (every_spec checked.2 i hi)).2 a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact ⟨_, he.1, step _ _ _ _ hp he.2⟩
  obtain ⟨i, hi, hp⟩ := h
  exact ⟨_, hp, (Bool.and_eq_true_iff.mp (every_spec checked.2 i hi)).1⟩

namespace Machine

/-- The same checker supports equality, inclusion, and disjointness. -/
def compare [DecidableEq Q] [DecidableEq R] (A : Machine n Q) (B : Machine n R)
    (g : Cover n (Q × R)) (r : Bool → Bool → Bool) : Bool :=
  decide (g.label 0 = (A.start, B.start)) &&
    g.check (fun p => r (A.accept p.1) (B.accept p.2))
      (fun p a q => decide (q = (A.step p.1 a, B.step p.2 a)))

theorem compare_sound [DecidableEq Q] [DecidableEq R]
    {A : Machine n Q} {B : Machine n R} {g : Cover n (Q × R)} {r : Bool → Bool → Bool}
    (h : A.compare B g r = true) (w : Word n) :
    r (A.accept (A.run w)) (B.accept (B.run w)) = true := by
  rw [compare, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨s, hs, hr⟩ := Cover.induct h.2 (fun u s => s = (A.run u, B.run u))
    h.1 (by
      intro u p a q hp he
      simp only [decide_eq_true_eq] at he
      rw [he, hp, run_snoc, run_snoc]) w
  rwa [hs] at hr

/-- Only equivalence matters here. Minimality of B is never assumed. -/
theorem Recognizes.transfer [DecidableEq Q] [DecidableEq R]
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
