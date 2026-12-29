import WalnutLean.Sequence
import WalnutLean.Tables

/-!
# Compare two letters at sums of indices without extra tracks

For an index i+j, keep the two states of the sequence automaton at i+j
and i+j+1. On the next input column the carry selects one of them.
For m summands we need m states. A constant offset c may require extending
this list through c. All the states and the choice of graph are untrusted.
-/

namespace WalnutLean.Carry

variable {n : Nat} {M : Binary}

structure Index (n : Nat) where
  tracks : List (Fin n)
  offset : Nat

def total (v : Env n) : List (Fin n) → Nat
  | [] => 0
  | i :: is => v i + total v is

def Index.value (s : Index n) (v : Env n) := total v s.tracks + s.offset

def Index.width (s : Index n) := max s.tracks.length (s.offset+1)

private theorem digit_sum (a : Col n) (ts : List (Fin n)) :
    total (digit a) ts ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons i ts ih => rw [total, List.length_cons]; have := digit_lt a i; omega

private theorem next (w : Word n) (a : Col n) (ts : List (Fin n)) :
    total (values (w ++ [a])) ts =
      2 * total (values w) ts + total (digit a) ts := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    simp only [total, values_snoc, ih]
    omega

abbrev States := Nat → Nat

def Index.init (s : Index n) (M : Binary) (u : States) :=
  every s.width fun j =>
    u j == (if j = 0 then M.start else M.step (u (j/2)) (j%2))

def Index.advance (s : Index n) (M : Binary) (u : States) (a : Col n) (v : States) :=
  let d := total (digit a) s.tracks
  every s.width fun j => v j == M.step (u ((d+j)/2)) ((d+j)%2)

private def Tracks (s : Index n) (M : Binary) (w : Word n) (u : States) :=
  ∀ j, j < s.width → u j = M.state (total (values w) s.tracks + j)

private theorem init_ok {s : Index n} {u : States} (h : s.init M u = true) :
    Tracks s M [] u := by
  have zero (ts : List (Fin n)) : total (values []) ts = 0 := by
    induction ts with
    | nil => rfl
    | cons i ts ih => simp [total, ih]
  intro j hj
  rw [zero, Nat.zero_add]
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have eq := beq_iff_eq.mp (every_spec h j hj)
    by_cases e : j = 0
    · subst j
      rw [Binary.state_zero]
      exact eq
    · rw [if_neg e, ih (j/2) (by omega) (by omega)] at eq
      rwa [Binary.state, dif_neg e]

private theorem advance_ok {s : Index n} {u v : States} {w : Word n} {a : Col n}
    (pad : M.Padded) (h : Tracks s M w u) (edge : s.advance M u a v = true) :
    Tracks s M (w ++ [a]) v := by
  intro j hj
  let d := total (digit a) s.tracks
  have bound : d ≤ s.width :=
    Nat.le_trans (digit_sum a _) (Nat.le_max_left _ _)
  let t := total (values w) s.tracks
  have decomp : 2 * t + d + j = 2 * (t + (d+j)/2) + (d+j)%2 := by omega
  rw [beq_iff_eq.mp (every_spec edge _ hj), next]
  change M.step (u ((d+j)/2)) ((d+j)%2) = M.state (2*t+d+j)
  rw [h _ (by omega), decomp, Binary.state_append pad _ _ (by omega)]

structure Row where
  out : Nat
  left : States
  right : States

def graph (n size l r : Nat) (target left right edges : Packed) : Cover n Row :=
  ⟨size, fun i => ⟨target.get i, fun j => left.get (l*i+j), fun j => right.get (r*i+j)⟩,
    edges.step n⟩

def check (M : Binary) (s t : Index n) (eq : Bool) (B : Machine n Nat) (g : Cover n Row) :=
  ((g.label 0).out == B.start && s.init M (g.label 0).left && t.init M (g.label 0).right) &&
  g.check (fun p =>
    B.accept p.out == ((M.output (p.left s.offset) == M.output (p.right t.offset)) == eq))
    (fun p a q => (q.out == B.step p.out a) &&
      s.advance M p.left a q.left && t.advance M p.right a q.right)

theorem proves (pad : M.Padded) (s t : Index n) (eq : Bool) (B : Machine n Nat)
    (g : Cover n Row) (h : check M s t eq B g = true)
    {f k : Env n → Nat} (hs : ∀ v, s.value v = f v) (ht : ∀ v, t.value v = k v) :
    B.Recognizes (fun v => if eq then M.get (f v) = M.get (k v)
                          else M.get (f v) ≠ M.get (k v)) := by
  intro w
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨p, ⟨run, x, y⟩, acc⟩ := Cover.induct h.2
    (fun u p => p.out = B.run u ∧ Tracks s M u p.left ∧ Tracks t M u p.right)
    ⟨beq_iff_eq.mp h.1.1.1, init_ok h.1.1.2, init_ok h.1.2⟩
    (by
      intro u p a q inv step
      rw [Bool.and_eq_true, Bool.and_eq_true] at step
      refine ⟨?_, advance_ok pad inv.2.1 step.1.2, advance_ok pad inv.2.2 step.2⟩
      rw [Machine.run_snoc, ← inv.1]
      exact beq_iff_eq.mp step.1.1) w
  rw [beq_iff_eq, run, x _ (by unfold Index.width; omega),
      y _ (by unfold Index.width; omega)] at acc
  simp only [Machine.accepts, acc, ← hs, ← ht]
  cases eq <;> simp [Binary.get, Index.value]

end WalnutLean.Carry
