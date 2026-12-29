import Lean.Elab.Term

/-! Optional syntax for large untrusted bit vectors. Produce a plain Nat
literal so no reader or computation method is trusted by the proof. -/

namespace WalnutLean

private def nybble (x : UInt8) : Nat :=
  if 48 ≤ x && x ≤ 57 then x.toNat - 48 else x.toNat - 87

-- A left-to-right scan multiplying a growing accumulator takes quadratic
-- time. Split large inputs into equal halves, using machine words at leaves.
private partial def unpack (bs : ByteArray) (lo hi : Nat) : Nat := Id.run do
  if hi - lo ≤ 15 then
    let mut q := 0
    for i in [lo:hi] do
      q := q * 16 + nybble bs[i]!
    return q
  let mid := (lo + hi) / 2
  return (unpack bs lo mid <<< (4 * (hi-mid))) ||| unpack bs mid hi

open Lean Elab Term in
scoped elab "mask% " digits:str : term => do
  let data := digits.getString.toUTF8
  if data.isEmpty || !data.data.all (fun b => (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)) then
    throwError "expected lowercase hexadecimal digits"
  return mkRawNatLit (unpack data 0 data.size)

end WalnutLean
