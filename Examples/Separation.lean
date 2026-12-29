import Examples.PrefixOptimal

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
