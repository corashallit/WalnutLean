import WalnutLean.Machine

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
