import WalnutLean.BulkProjection
import Examples.PrefixBound

/-!
# A lower bound for exact preimages

For the source a = 2^r ∧ P r x, the empty suffix gives this condition
itself. Prepending visible zeros gives all the conditions a = 2^j ∧ P j x
down to j = 0. Four further conditions describe what can happen when
the hidden 1 is inside the suffix. Any exact graph must distinguish all
r+5 cases, independently of the state numbering or the answer machine.
-/

namespace Examples.BulkMinimum

open WalnutLean WalnutLean.Bulk Examples.StateBound

variable {A : Machine 2 Nat} {m : Nat} {d : Data} {p q : Route}
  {paths : List (List Bool)} {g : Graph}

def source (j a x : Nat) := a = 2^j ∧ P j x

private def Has (A : Machine 2 Nat) (g : Graph) (F : Nat → Nat → Prop) :=
  ∃ i : Fin g.size, ∀ w : Word 2,
    (g.label i.val).1.testBit (A.run w) = true ↔ F (values w 0) (values w 1)

private theorem below (h : closed A m = true) (w : Word 2) : A.run w < m := by
  rw [closed, Bool.and_eq_true] at h
  induction w using snocInduction with
  | nil => exact Nat.le_of_ble_eq_true h.1
  | snoc w a ih =>
    rw [Machine.run_snoc]
    exact Nat.le_of_ble_eq_true (allCols_spec (every_spec h.2 _ ih) a)

private theorem first {r : Nat} (ha : A.Recognizes (fun v => source r (v 0) (v 1)))
    (ok : projection A m d p q g paths = true) : Has A g (source r) := by
  rw [projection, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    root, Bool.and_eq_true, Cover.check, Bool.and_eq_true] at ok
  refine ⟨⟨0, Nat.le_of_ble_eq_true ok.2.1⟩, ?_⟩
  intro w
  rw [beq_iff_eq.mp (every_spec ok.1.1.2.2 _ (below ok.1.1.1 w))]
  exact ha w

private theorem next {F G : Nat → Nat → Prop} (ok : projection A m d p q g paths = true)
    (h : Has A g F) (b : Col 1)
    (e : ∀ a x, (F (2*a) (2*x+digit b 0) ∨ F (2*a+1) (2*x+digit b 0)) ↔ G a x) :
    Has A g G := by
  rw [projection, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Cover.check, Bool.and_eq_true] at ok
  obtain ⟨i, hi⟩ := h
  have step := allCols_spec (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ i.isLt)).2 b
  rw [Bool.and_eq_true, extendSets, Bool.and_eq_true] at step
  refine ⟨⟨_, Nat.le_of_ble_eq_true step.1⟩, ?_⟩
  intro w
  have at_bit (c : Bool) := hi (w ++ [pushBit b c])
  simp only [Machine.run_snoc, values_snoc, digit_push_zero,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, digit_succ, drop_push] at at_bit
  rw [beq_iff_eq.mp (every_spec step.2.2 _ (below ok.1.1.1 w)),
    Bool.or_eq_true, at_bit false, at_bit true]
  simpa using e (values w 0) (values w 1)

private theorem chain (ok : projection A m d p q g paths = true) {r : Nat}
    (h : Has A g (source r)) {j : Nat} (hj : j ≤ r) : Has A g (source j) := by
  induction r with
  | zero => exact (show j = 0 by omega).symm ▸ h
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hj with e | lt
    · exact e.symm ▸ h
    apply ih _ (by omega)
    apply next ok h (blank 1)
    intro a x
    simp only [source, digit_blank, Nat.add_zero, even_step, Nat.pow_succ]
    have eq : 2*a = 2^r*2 ↔ a = 2^r := by omega
    have ne : 2*a+1 ≠ 2^r*2 := by omega
    simp [eq, ne]

private def condition (i a x : Nat) : Prop :=
  match i with
  | 0 => False
  | 1 => a = 0
  | 2 => a = 0 ∧ P 0 x
  | 3 => a = 0 ∧ ¬ P 0 x
  | k+4 => source k a x

private theorem forced (ok : projection A m d p q g paths = true) {r : Nat}
    (h : Has A g (source r)) {i : Nat} (hi : i < r+5) : Has A g (condition i) := by
  have base := chain ok h (Nat.zero_le r)
  have neg : Has A g (condition 3) := by
    apply next ok base 1
    intro a x
    simp only [condition, source, Nat.pow_zero, show digit (1 : Col 1) 0 = 1 by decide,
      odd_zero, show 2*a ≠ 1 by omega, show 2*a+1 = 1 ↔ a = 0 by omega]
    simp <;> omega
  match i with
  | 0 =>
    apply next ok neg (blank 1)
    intro a x
    simp [condition, yes]
  | 1 =>
    apply next ok base (blank 1)
    intro a x
    simp [condition, source, yes]
    omega
  | 2 =>
    apply next ok neg 1
    intro a x
    simp [condition, show digit (1 : Col 1) 0 = 1 by decide, odd_zero] <;> omega
  | 3 => exact neg
  | k+4 => exact chain ok h (show k ≤ r by omega)

private theorem tagged (i k : Nat) :
    condition i (2^k) 0 ↔ i = k+4 := by
  match i with
  | 0 => simp [condition]
  | 1 | 2 | 3 => simp [condition] <;> omega
  | j+4 =>
    have atZero : P j 0 := by
      induction j with
      | zero => exact yes 0
      | succ j ih => exact (even_step j 0).mpr ih
    simp [condition, source, atZero, Nat.pow_right_inj (show 1 < 2 by decide), eq_comm]

private theorem distinguish (i j : Nat)
    (e : ∀ a x, condition i a x ↔ condition j a x) : i = j := by
  by_cases hi : 4 ≤ i
  · have h := e (2^(i-4)) 0
    rw [tagged, tagged] at h
    omega
  by_cases hj : 4 ≤ j
  · have h := e (2^(j-4)) 0
    rw [tagged, tagged] at h
    omega
  have y : P 0 0 := yes 0
  have n : ¬P 0 1 := no 0
  have u := e 0 0
  have v := e 0 1
  have four (t : Nat) (ht : ¬4 ≤ t) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases four i hi with rfl|rfl|rfl|rfl <;>
    rcases four j hj with rfl|rfl|rfl|rfl <;> simp [condition, y, n] at u v ⊢

/-- Even changing the source machine cannot save a node in this format. -/
theorem lower {r : Nat} (ha : A.Recognizes (fun v => source r (v 0) (v 1)))
    (ok : projection A m d p q g paths = true) : r+5 ≤ g.size := by
  have h (i : Fin (r+5)) := forced ok (first ha ok) i.isLt
  apply PrefixBound.le_of_fin_injection (fun i => Classical.choose (h i))
  intro i j e
  apply Fin.ext
  apply distinguish
  intro a x
  obtain ⟨w, hw⟩ := exists_word (n := 2) (extend a (fun _ => x))
  have u := Classical.choose_spec (h i) w
  have v := Classical.choose_spec (h j) w
  rw [e] at u
  have iff := u.symm.trans v
  rw [hw] at iff
  exact iff

end Examples.BulkMinimum
