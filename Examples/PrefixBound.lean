import Examples.Histories
import WalnutLean.Tables

/-!
# A lower bound on the size of every prefix certificate

The source machine has two tracks, hidden y and visible x. The only
possible witnesses are y = 2^r and y = 2^(r+1). At an accepting state,
one more zero column tells us which witness was used. This observation
does not depend on the source machine's representation.
-/

namespace Examples.PrefixBound

open WalnutLean Examples.StateBound Examples.Histories

def Witness (r x y : Nat) : Prop :=
  (y = 2^r ∧ P r x) ∨ (y = 2^(r+1) ∧ P (r+1) x)

variable {r : Nat} {A : Machine 2 Nat} {g : Machine.Lower 1} {paths : List (List Bool)}

def Correct (r : Nat) (A : Machine 2 Nat) :=
  A.Recognizes (fun v => Witness r (v 1) (v 0))

private def idx (g : Machine.Lower 1) (w : Word 1) := w.foldl g.edge 0

private theorem snoc (w : Word 1) (a : Col 1) :
    idx g (w ++ [a]) = g.edge (idx g w) a := by simp [idx, List.foldl_append]

/-- The deterministic path through the certificate ends with at least one
    accepting source state. Every state in its label is supported. -/
private theorem reached (ok : A.backward (constant 1 true) g paths = true)
    (w : Word 1) : idx g w < g.size ∧
      (∀ q ∈ (g.label (idx g w)).2, A.Lifts w q) ∧
      ∃ q ∈ (g.label (idx g w)).2, A.accept q = true := by
  rw [Machine.backward, Bool.and_eq_true, decide_eq_true_eq, Cover.check,
      Bool.and_eq_true] at ok
  have inv : idx g w < g.size ∧ ∀ q ∈ (g.label (idx g w)).2, A.Lifts w q := by
    induction w using snocInduction with
    | nil =>
      change 0 < g.size ∧ ∀ q ∈ (g.label 0).2, A.Lifts [] q
      rw [ok.1]
      refine ⟨Nat.le_of_ble_eq_true ok.2.1, ?_⟩
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨Machine.hidden 1 p, p.length, by simp [Machine.hidden_drop], rfl⟩
    | snoc w a ih =>
      have step := allCols_spec (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ ih.1)).2 a
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at step
      rw [snoc]
      refine ⟨Nat.le_of_ble_eq_true step.1, ?_⟩
      intro q hq
      obtain ⟨s, hs, b, hb⟩ := Machine.successors_spec A a _ _ (step.2.2 q hq)
      obtain ⟨u, k, hu, he⟩ := ih.2 s hs
      exact ⟨u ++ [pushBit a b], k, by simp [hu], by rw [Machine.run_snoc, he, hb]⟩
  exact ⟨inv.1, inv.2, List.any_eq_true.mp
    (Bool.and_eq_true_iff.mp (every_spec ok.2.2 _ inv.1)).1⟩

private theorem identify (ha : Correct r A) {w : Word 1} {q : Nat}
    (support : A.Lifts w q) (accept : A.accept q = true) :
    (A.accept (A.step q (blank 2)) = true ∧ P r (values w 0)) ∨
    (A.accept (A.step q (blank 2)) ≠ true ∧ P (r+1) (values w 0)) := by
  obtain ⟨u, k, hu, e⟩ := support
  have hx : values u 1 = values w 0 := congrFun (values_extend hu) 1
  have hw : A.accepts u := by rwa [Machine.accepts, e]
  have hs : A.accept (A.step q (blank 2)) = true ↔
      Witness r (2*values u 1) (2*values u 0) := by
    have t := ha (u ++ [blank 2])
    simpa only [Machine.accepts, Machine.run_snoc, e, values_snoc, digit_blank,
                Nat.add_zero] using t
  rw [← hx]
  rcases (ha u).mp hw with ⟨hy, hp⟩ | ⟨hy, hp⟩
  · exact .inl ⟨hs.mpr (.inr ⟨by rw [hy, Nat.pow_succ]; omega,
      (even_step _ _).mpr hp⟩), hp⟩
  · refine .inr ⟨?_, hp⟩
    intro ht
    have h := Nat.two_pow_pos r
    rw [Nat.pow_succ] at hy
    rcases hs.mp ht with ⟨e, _⟩ | ⟨e, _⟩
    · omega
    · rw [Nat.pow_succ] at e
      omega

/-- Equal cover indices imply a common successful choice of distance. -/
private theorem common (ha : Correct r A) (ok : A.backward (constant 1 true) g paths = true)
    {u v : Word 1} (e : idx g u = idx g v) :
    (P r (values u 0) ∧ P r (values v 0)) ∨
    (P (r+1) (values u 0) ∧ P (r+1) (values v 0)) := by
  obtain ⟨_, lu, q, hq, h⟩ := reached ok u
  have lv := (reached ok v).2.1
  rw [← e] at lv
  rcases identify ha (lu q hq) h with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases identify ha (lv q hq) h with ⟨c, d⟩ | ⟨c, d⟩
  · exact .inl ⟨b, d⟩
  · exact (c a).elim
  · exact (a c).elim
  · exact .inr ⟨b, d⟩

private theorem compatible (ha : Correct r A)
    (ok : A.backward (constant 1 true) g paths = true) {u v : Word 1}
    (e : idx g u = idx g v) : Compatible (r+2) (values u 0) (values v 0) := by
  have z (k) : idx g (zeros u k) = idx g (zeros v k) := by
    induction k with
    | zero => exact e
    | succ k ih => rw [zeros, zeros, snoc, snoc, ih]
  intro i hi
  have step := common ha ok (z (r-i))
  have lo (w) : P r (values (zeros w (r-i)) 0) ↔ P i (values w 0) := by
    have a := observe w i (r-i)
    rwa [show i+(r-i) = r by omega] at a
  have up (w) : P (r+1) (values (zeros w (r-i)) 0) ↔ P (i+1) (values w 0) := by
    have a := observe w (i+1) (r-i)
    rwa [show i+1+(r-i) = r+1 by omega] at a
  rwa [lo, lo, up, up] at step

private theorem agree (ha : Correct r A) (ok : A.backward (constant 1 true) g paths = true)
    {u v : Word 1} (e : idx g u = idx g v) : P 0 (values u 0) ↔ P 0 (values v 0) := by
  have es : idx g (u ++ [1]) = idx g (v ++ [1]) := by rw [snoc, snoc, e]
  have c := compatible ha ok es 0 (by omega)
  rw [values_snoc, values_snoc, show digit (1 : Col 1) 0 = 1 by decide +kernel,
      odd_zero, odd_zero, odd_step, odd_step] at c
  exact c.elim (fun h => iff_of_false h.1 h.2) (fun h => iff_of_true h.1 h.2)

theorem le_of_fin_injection {m n : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  have nd : (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn]
    intro eq
    have e := congrArg Fin.val (inj _ _ eq)
    exact Nat.ne_of_lt lt e
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simpa using le

/-- For every correct source, every successful prefix proof of the universal
    projection must have at least M(r+3) nodes. -/
theorem lower (ha : Correct r A) (ok : A.backward (constant 1 true) g paths = true) :
    M (r+3) ≤ g.size := by
  let name (i : Fin (M (r+3))) : Env 1 := fun _ => pack (r+3) i.val / 2
  let word (i) := Classical.choose (exists_word (name i))
  have enc (i) : values (word i) = name i := Classical.choose_spec (exists_word (name i))
  apply le_of_fin_injection (fun i => ⟨idx g (word i), (reached ok (word i)).1⟩)
  intro i j h
  have e : idx g (word i) = idx g (word j) := congrArg Fin.val h
  apply Fin.ext
  apply inject (r+2) _ _ i.isLt j.isLt
  · have c := compatible ha ok e
    rw [enc, enc] at c
    exact c
  · have a := agree ha ok e
    rw [enc, enc] at a
    exact a

theorem at26 (ha : Correct 26 A) (ok : A.backward (constant 1 true) g paths = true) :
    3329 ≤ g.size := by
  have h := lower ha ok
  rwa [show M (26+3) = 3329 by decide +kernel] at h

end Examples.PrefixBound
