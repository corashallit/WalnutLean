import WalnutLean.Bulk
import WalnutLean.Projection

/-!
# Check both directions of a projection by reading backwards

The source has two input tracks. The answer has one and may be large.
Each node holds two bit sets. For a suffix w, they record all states from
which the source and the answer can finish successfully. In the source
there is a choice of the hidden digit at every step. In the answer the
checked column program acts on the entire bit set at once.

Unlike Machine.suffix we check exact sets in both machines. This can
make one graph suffice for both inclusions. There are no hypotheses
about the words or arithmetic being recognized.
-/

namespace WalnutLean.Bulk

open Machine

abbrev Graph := Cover 1 (Nat × Nat)

def closed (A : Machine 2 Nat) (m : Nat) : Bool :=
  Nat.ble A.start.succ m &&
  every m fun q => allCols 2 fun a => Nat.ble (A.step q a).succ m

def root (A : Machine 2 Nat) (m : Nat) (d : Data) (g : Graph) : Bool :=
  (g.label 0).2 == d.final &&
  every m fun q => (g.label 0).1.testBit q == A.accept q

/-- Visible leading zeros may hide significant digits. For one inclusion,
    use zero padding on the answer. For the other, give paths in the source. -/
def agree (A : Machine 2 Nat) (m : Nat) (paths : List (List Bool))
    (s : Nat × Nat) : Bool :=
  (!s.1.testBit A.start || s.2.testBit 0) &&
  (!s.2.testBit 0 || paths.any fun path =>
    let t := A.run (hidden 1 path)
    Nat.ble t.succ m && s.1.testBit t)

def extendSets (A : Machine 2 Nat) (m : Nat) (d : Data) (p q : Route)
    (s : Nat × Nat) (a : Col 1) (t : Nat × Nat) : Bool :=
  (t.2 == preimage d.size (if digit a 0 = 0 then p else q) s.2) &&
  every m fun i =>
    t.1.testBit i == (s.1.testBit (A.step i (pushBit a false)) ||
                       s.1.testBit (A.step i (pushBit a true)))

def projection (A : Machine 2 Nat) (m : Nat) (d : Data) (p q : Route)
    (g : Graph) (paths : List (List Bool)) : Bool :=
  closed A m && root A m d g &&
  (d.machine.step 0 (blank 1) == 0) &&
  g.check (agree A m paths) (extendSets A m d p q)

private def Lift (A : Machine 2 Nat) (w : Word 1) (i : Nat) : Prop :=
  ∃ u : Word 2, u.map dropBit = w ∧ A.accept (u.foldl A.step i) = true

private theorem lift_cons (A : Machine 2 Nat) (w : Word 1) (i : Nat) (a : Col 1) :
    Lift A (a :: w) i ↔
      Lift A w (A.step i (pushBit a false)) ∨ Lift A w (A.step i (pushBit a true)) := by
  constructor
  · rintro ⟨_ | ⟨b, u⟩, hu, he⟩
    · contradiction
    simp only [List.map_cons, List.cons.injEq] at hu
    obtain ⟨rfl, hu⟩ := hu
    have : b = pushBit (dropBit b) false ∨ b = pushBit (dropBit b) true := by
      simp only [Fin.ext_iff, pushBit, dropBit, Bool.toNat_false, Bool.toNat_true]
      omega
    rcases this with h | h
    · exact .inl ⟨u, hu, h ▸ he⟩
    · exact .inr ⟨u, hu, h ▸ he⟩
  · rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · exact ⟨pushBit a false :: u, by simp [hu], he⟩
    · exact ⟨pushBit a true :: u, by simp [hu], he⟩

private def Claims (A : Machine 2 Nat) (m : Nat) (d : Data) (w : Word 1)
    (s : Nat × Nat) : Prop :=
  (∀ i, i < m → (s.1.testBit i = true ↔ Lift A w i)) ∧
  (∀ j, j < d.size → s.2.testBit j = d.machine.accept (w.foldl d.machine.step j))

variable {A : Machine 2 Nat} {m : Nat} {d : Data} {p q : Route}
  {paths : List (List Bool)} {g : Graph}

private theorem step_claims (hc : closed A m = true)
    (h₀ : check d.size p d.zero = true) (h₁ : check d.size q d.one = true)
    {w : Word 1} {s t : Nat × Nat} {a : Col 1}
    (h : Claims A m d w s) (e : extendSets A m d p q s a t = true) :
    Claims A m d (a :: w) t := by
  rw [closed, Bool.and_eq_true] at hc
  rw [extendSets, Bool.and_eq_true, beq_iff_eq] at e
  constructor
  · intro i hi
    have lt (b : Bool) : A.step i (pushBit a b) < m :=
      Nat.le_of_ble_eq_true (allCols_spec (every_spec hc.2 i hi) _)
    rw [beq_iff_eq.mp (every_spec e.2 i hi), Bool.or_eq_true,
      h.1 _ (lt false), h.1 _ (lt true), lift_cons]
  · intro j hj
    rw [e.1, List.foldl_cons]
    change _ = d.machine.accept (w.foldl d.machine.step
      (if digit a 0 = 0 then read d.zero j else read d.one j))
    split
    · rw [preimage_bit hj, (sound h₀ hj).1]
      exact h.2 _ (sound h₀ hj).2
    · rw [preimage_bit hj, (sound h₁ hj).1]
      exact h.2 _ (sound h₁ hj).2

private theorem inspect (pos : 0 < d.size)
    (h₀ : check d.size p d.zero = true) (h₁ : check d.size q d.one = true)
    (ok : projection A m d p q g paths = true) (w : Word 1) :
    (Lift A w A.start → d.machine.accepts w) ∧ (d.machine.accepts w → A.image w) := by
  rw [projection, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
  have hc := ok.1.1.1
  have hr := ok.1.1.2
  rw [root, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨s, hs, good⟩ := Cover.induct ok.2
    (fun v s => Claims A m d v.reverse s)
    (by
      constructor
      · intro i hi
        rw [beq_iff_eq.mp (every_spec hr.2 i hi)]
        simp [Lift]
      · intro j _
        rw [hr.1]
        rfl)
    (by
      intro v s a t h e
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil]
      exact step_claims hc h₀ h₁ h e) w.reverse
  rw [List.reverse_reverse] at hs
  rw [agree, Bool.and_eq_true] at good
  have accept : s.2.testBit 0 = true ↔ d.machine.accepts w := by
    rw [hs.2 _ pos]
    rfl
  constructor
  · intro ha
    have lt : A.start < m := by
      rw [closed, Bool.and_eq_true] at hc
      exact Nat.le_of_ble_eq_true hc.1
    apply accept.mp
    simpa [(hs.1 _ lt).mpr ha] using good.1
  · intro hb
    have e := good.2
    rw [accept.mpr hb, Bool.not_true, Bool.false_or, List.any_eq_true] at e
    obtain ⟨path, _, e⟩ := e
    rw [Bool.and_eq_true] at e
    obtain ⟨u, hu, he⟩ := (hs.1 _ (Nat.le_of_ble_eq_true e.1)).mp e.2
    exact ⟨hidden 1 path ++ u, path.length, by rw [List.map_append, hidden_drop, hu],
      by simpa only [Machine.accepts, Machine.run, List.foldl_append] using he⟩

theorem project {P : Env 2 → Prop} (spec : A.Recognizes P)
    (pos : 0 < d.size) (h₀ : check d.size p d.zero = true)
    (h₁ : check d.size q d.one = true) (ok : projection A m d p q g paths = true) :
    d.machine.Recognizes (fun v => ∃ x, P (extend x v)) := by
  intro w
  change d.machine.accepts w ↔ ∃ x, P (extend x (values w))
  rw [← spec.image_iff w]
  refine ⟨(inspect pos h₀ h₁ ok w).2, ?_⟩
  rintro ⟨u, k, hu, ha⟩
  have b := (inspect pos h₀ h₁ ok _).1 ⟨u, hu, ha⟩
  rw [projection, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  unfold Machine.accepts at b
  rwa [d.machine.run_pad ok.1.2] at b

end WalnutLean.Bulk
