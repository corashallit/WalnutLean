import Std

/-!
# Synchronous binary words, most significant column first

Track 0 is the low bit **within a column**. A word may be empty and may start
with zeros. Thus different words can name the same tuple of natural numbers.
-/

namespace WalnutLean

abbrev Col (n : Nat) := Fin (2 ^ n)
abbrev Word (n : Nat) := List (Col n)
abbrev Env (n : Nat) := Fin n → Nat

variable {n m : Nat}

def digit (a : Col n) (i : Fin n) : Nat := (a.val.testBit i.val).toNat

theorem digit_lt (a : Col n) (i : Fin n) : digit a i < 2 := by
  unfold digit
  cases a.val.testBit i.val <;> decide

def blank (n : Nat) : Col n := ⟨0, Nat.two_pow_pos _⟩

@[simp] theorem digit_blank (i : Fin n) : digit (blank n) i = 0 := by
  simp [blank, digit]

def pushBit (a : Col n) (b : Bool) : Col (n+1) :=
  ⟨2 * a.val + b.toNat, by
    have := a.isLt
    rw [Nat.pow_succ]
    cases b <;> simp <;> omega⟩

def dropBit (a : Col (n+1)) : Col n :=
  ⟨a.val / 2, by
    have h := a.isLt
    have he : 2 ^ (n+1) = 2 ^ n * 2 := Nat.pow_succ _ _
    omega⟩

@[simp] theorem drop_push (a : Col n) (b : Bool) : dropBit (pushBit a b) = a := by
  apply Fin.ext
  simp only [dropBit, pushBit]
  cases b <;> simp <;> omega

@[simp] theorem digit_push_zero (a : Col n) (b : Bool) :
    digit (pushBit a b) 0 = b.toNat := by
  simp only [digit, pushBit, Fin.val_zero, Nat.testBit_zero]
  cases b <;> simp <;> omega

theorem digit_succ (a : Col (n+1)) (i : Fin n) :
    digit a i.succ = digit (dropBit a) i := by
  simp [digit, Nat.testBit_succ, dropBit]

/-- Build a column in the order given by a function on the track indices. -/
def select (a : Col n) : {m : Nat} → (Fin m → Fin n) → Col m
  | 0, _ => blank 0
  | _ + 1, f => pushBit (select a (fun i => f i.succ)) (a.val.testBit (f 0).val)

@[simp] theorem digit_select (a : Col n) (f : Fin m → Fin n) (i : Fin m) :
    digit (select a f) i = digit a (f i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [select, digit_push_zero]; rfl
    | succ i => rw [select, digit_succ, drop_push, ih]

def values (w : Word n) : Env n := fun i => w.foldl (fun v a => 2*v + digit a i) 0

@[simp] theorem values_nil (i : Fin n) : values [] i = 0 := rfl

@[simp] theorem values_snoc (w : Word n) (a : Col n) (i : Fin n) :
    values (w ++ [a]) i = 2 * values w i + digit a i := by
  simp [values, List.foldl_append]

theorem snocInduction {α : Type} {P : List α → Prop} (w : List α)
    (nil : P []) (snoc : ∀ (u : List α) (a : α), P u → P (u ++ [a])) : P w := by
  suffices ∀ t, P (List.reverse t) by simpa using this w.reverse
  intro t
  induction t with
  | nil => exact nil
  | cons a u ih => simpa using snoc _ a ih

@[simp] theorem values_pad (k : Nat) (w : Word n) :
    values (List.replicate k (blank n) ++ w) = values w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simpa [values, List.replicate_succ] using congrFun ih i

theorem values_drop (w : Word (n+1)) (i : Fin n) :
    values (w.map dropBit) i = values w i.succ := by
  induction w using snocInduction with
  | nil => rfl
  | snoc u a ih => simp [digit_succ, ih]

theorem values_select (w : Word n) (f : Fin m → Fin n) :
    values (w.map (fun a => select a f)) = fun i => values w (f i) := by
  funext i
  induction w using snocInduction with
  | nil => rfl
  | snoc u a ih => simp [ih]

def extend (x : Nat) (v : Env n) : Env (n+1) := Fin.cases x v

@[simp] theorem extend_zero (x : Nat) (v : Env n) : extend x v 0 = x := rfl

@[simp] theorem extend_succ (x : Nat) (v : Env n) (i : Fin n) :
    extend x v i.succ = v i := by simp [extend]

theorem values_extend {w : Word n} {u : Word (n+1)} {k : Nat}
    (h : u.map dropBit = List.replicate k (blank n) ++ w) :
    values u = extend (values u 0) (values w) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [← values_drop, h, values_pad, extend_succ]

private theorem split_bit (x : Nat) :
    2 * (x / 2) + (decide (x % 2 = 1)).toNat = x := by
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

/-- A hidden number may require more digits than every visible input. -/
theorem lift_number (w : Word n) (x : Nat) :
    ∃ u : Word (n+1), ∃ k : Nat, values u 0 = x ∧
      u.map dropBit = List.replicate k (blank n) ++ w := by
  induction w using snocInduction generalizing x with
  | nil =>
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases hx : x = 0
      · exact ⟨[], 0, hx.symm, rfl⟩
      obtain ⟨u, k, hu, hk⟩ := ih (x / 2) (by omega)
      refine ⟨u ++ [pushBit (blank n) (decide (x % 2 = 1))], k+1, ?_, ?_⟩
      · rw [values_snoc, hu, digit_push_zero, split_bit]
      · simp [hk, List.replicate_succ']
  | snoc w a ih =>
    obtain ⟨u, k, hu, hk⟩ := ih (x / 2)
    refine ⟨u ++ [pushBit a (decide (x % 2 = 1))], k, ?_, ?_⟩
    · rw [values_snoc, hu, digit_push_zero, split_bit]
    · simp [hk]

theorem exists_word (v : Env n) : ∃ w : Word n, values w = v := by
  induction n with
  | zero => exact ⟨[], funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (fun i => v i.succ)
    obtain ⟨u, k, hu, hk⟩ := lift_number w (v 0)
    refine ⟨u, ?_⟩
    rw [values_extend hk, hu, hw]
    funext i
    cases i using Fin.cases <;> simp

end WalnutLean
