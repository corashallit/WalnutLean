import Examples.PrefixBound
import WalnutLean.Suffix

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
