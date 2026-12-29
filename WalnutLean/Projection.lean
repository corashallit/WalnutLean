import WalnutLean.Machine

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
