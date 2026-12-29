import WalnutLean.Symbolic

/-!
# Two ways to get lower bounds on projection certificates

* Fix a visible track to zero. If the answer on that slice is always true,
  any prefix proof restricts to one of at most the same size on the slice.
* Given the forward inclusion, a suffix proof is in particular a deterministic
  machine for the answer read backwards. Words distinguishable by prepending
  a common context must lead to different nodes.
-/

namespace Examples.ProjectionLimits

open WalnutLean

variable {n : Nat} {A : Machine (n+1) Nat} {B : Machine n Nat}
  {ps : List (List Bool)}

/-- Add a zero as the highest-numbered track of a column. -/
def fill (a : Col n) : Col (n+1) :=
  ⟨a.val, by rw [Nat.pow_succ]; have := a.isLt; omega⟩

theorem slice {A : Machine (n+2) Nat} {B : Machine (n+1) Nat} {g : Machine.Lower (n+1)}
    (all : ∀ w : Word n, B.accepts (w.map fill)) (ok : A.backward B g ps = true) :
    ∃ h : Machine.Lower n, h.size = g.size ∧
      (A.pre fill).backward (constant n true) h ps = true := by
  classical
  rw [Machine.backward, Bool.and_eq_true, decide_eq_true_eq, Cover.check,
      Bool.and_eq_true] at ok
  let OnSlice (i : Nat) := ∃ w : Word n, B.run (w.map fill) = (g.label i).1
  have root : OnSlice 0 := ⟨[], by rw [ok.1]; rfl⟩
  have size : 0 < g.size := Nat.le_of_ble_eq_true ok.2.1
  -- Rows not used by this restriction can be copies of the root row.
  let row (i : Nat) := if OnSlice i then i else 0
  have valid (i : Nat) (hi : i < g.size) : row i < g.size ∧ OnSlice (row i) := by
    unfold row
    split
    · exact ⟨hi, by assumption⟩
    · exact ⟨size, root⟩
  let h : Machine.Lower n :=
    ⟨g.size, fun i => (0, (g.label (row i)).2), fun i a => g.edge (row i) (fill a)⟩
  refine ⟨h, rfl, Machine.backward_intro size ?_ ?_ ?_⟩
  · have e (p : List Bool) : (A.pre fill).run (Machine.hidden n p) =
        A.run (Machine.hidden (n+1) p) := by
      rw [Machine.run_pre, Machine.hidden, List.map_map]
      rfl
    simp only [h, row, if_pos root, ok.1, e]
    rfl
  · intro i hi _
    obtain ⟨lt, w, hw⟩ := valid i hi
    have accept : B.accept (g.label (row i)).1 = true := hw ▸ all w
    have good := (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ lt)).1
    rw [accept] at good
    exact List.any_eq_true.mp good
  · intro i hi a
    obtain ⟨lt, w, hw⟩ := valid i hi
    have step := allCols_spec (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ lt)).2 (fill a)
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at step
    let j := g.edge (row i) (fill a)
    have slice_j : OnSlice j := ⟨w ++ [a], by
      rw [List.map_append, List.map_singleton, Machine.run_snoc, hw]
      exact step.2.1⟩
    refine ⟨Nat.le_of_ble_eq_true step.1, rfl, ?_⟩
    intro q hq
    change q ∈ (g.label (row j)).2 at hq
    rw [show row j = j from if_pos slice_j] at hq
    obtain ⟨t, ht, b, hb⟩ := Machine.successors_spec A _ _ _ (step.2.2 q hq)
    exact ⟨t, ht, b, hb⟩

def index (g : Machine.Suffix n) (w : Word n) := w.reverse.foldl g.edge 0

variable {g : Machine.Suffix n}

theorem read_backwards (ok : A.suffix B g ps = true)
    (sound : ∀ w, A.image w → B.accepts w) (w : Word n) :
    index g w < g.size ∧ (B.accepts w ↔ B.start ∉ (g.label (index g w)).1) := by
  rw [Machine.suffix, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.all_eq_true, Cover.check, Bool.and_eq_true] at ok
  have inv : index g w < g.size ∧
      (∀ q ∈ (g.label (index g w)).1, B.accept (w.foldl B.step q) = false) ∧
      (∀ q ∈ (g.label (index g w)).2, ∃ u : Word (n+1),
        u.map dropBit = w ∧ A.accept (u.foldl A.step q) = true) := by
    induction w with
    | nil => exact ⟨Nat.le_of_ble_eq_true ok.2.1,
        fun q h => (Bool.not_eq_true' _).mp (ok.1.1 q h),
        fun q h => ⟨[], rfl, ok.1.2 q h⟩⟩
    | cons a w ih =>
      have step := allCols_spec (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ ih.1)).2 a
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at step
      rw [show index g (a :: w) = g.edge (index g w) a by simp [index, List.foldl_append]]
      refine ⟨Nat.le_of_ble_eq_true step.1,
        fun q h => ih.2.1 _ (Machine.stateBits_spec.mp (step.2.1 q h)), ?_⟩
      intro q hq
      have h : ∃ b, A.step q (pushBit a b) ∈ (g.label (index g w)).2 := by
        rcases Bool.or_eq_true_iff.mp (step.2.2 q hq) with e | e
        · exact ⟨false, Machine.stateBits_spec.mp e⟩
        · exact ⟨true, Machine.stateBits_spec.mp e⟩
      obtain ⟨b, hb⟩ := h
      obtain ⟨u, hu, he⟩ := ih.2.2 _ hb
      exact ⟨pushBit a b :: u, by simp [hu], he⟩
  refine ⟨inv.1, fun yes bad => Bool.false_ne_true ((inv.2.1 _ bad).symm.trans yes), ?_⟩
  intro good
  have test := (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ inv.1)).1
  rw [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at test
  obtain ⟨p, _, hp⟩ := test.resolve_left good
  obtain ⟨u, hu, he⟩ := inv.2.2 _ (List.contains_iff_mem.mp hp)
  apply sound
  refine ⟨Machine.hidden n p ++ u, p.length, by simp [Machine.hidden_drop, hu], ?_⟩
  rw [Machine.accepts, Machine.run, List.foldl_append]
  exact he

theorem context (ok : A.suffix B g ps = true) (sound : ∀ w, A.image w → B.accepts w)
    {u v : Word n} (e : index g u = index g v) (p : Word n) :
    B.accepts (p ++ u) ↔ B.accepts (p ++ v) := by
  have same : index g (p ++ u) = index g (p ++ v) := by
    unfold index at *
    simp only [List.reverse_append, List.foldl_append, e]
  rw [(read_backwards ok sound _).2, (read_backwards ok sound (p ++ v)).2, same]

end Examples.ProjectionLimits
