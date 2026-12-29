import Std

namespace Examples.ThueMorse

def thueMorse : Nat → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorse ((n + 1) / 2)
    else !thueMorse ((n + 1) / 2)

end Examples.ThueMorse
