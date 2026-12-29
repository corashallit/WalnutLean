import Examples.Direct

/-!
A direct control for the full classification. If an odd step 2a+1 avoids
monochromatic triples, comparing adjacent starts forces a period a or a+1.
The Thue–Morse word has no positive period.
-/

namespace Examples.Direct

open Examples.ThueMorse

private def Avoids (d : Nat) :=
  ∀ x, thueMorse x ≠ thueMorse (x+d) ∨ thueMorse x ≠ thueMorse (x+2*d)

private theorem period (d : Nat) (h : ∀ i, thueMorse i = thueMorse (i+d)) :
    d = 0 := by
  by_cases hd : d = 0
  · exact hd
  obtain ⟨a, he | he⟩ : ∃ a, d = 2*a ∨ d = 2*a+1 := ⟨d/2, by omega⟩
  · have p := period a (fun i => by
      have e := h (2*i)
      rwa [he, show 2*i+2*a = 2*(i+a) by omega, even, even] at e)
    omega
  · have u := h 1
    have v := h 2
    rw [he, show 1+(2*a+1) = 2*(a+1) by omega, even] at u
    rw [he, show 2+(2*a+1) = 2*(a+1)+1 by omega, odd, ← u] at v
    exact (show thueMorse 2 ≠ !thueMorse 1 by decide +kernel).elim v
termination_by d
decreasing_by omega

private theorem adjacent (a n : Nat) (h : Avoids (2*a+1)) (e : ∃ k, n+a = 2*k) :
    thueMorse n ≠ thueMorse (n+(2*a+1)) := by
  rintro eq
  obtain ⟨k, hk⟩ := e
  have u := h (2*n)
  have v := h (2*n+1)
  rw [show 2*n+(2*a+1) = 2*(2*k)+1 by omega,
    show 2*n+2*(2*a+1) = 2*(n+(2*a+1)) by omega,
    even, odd, even, even, ← eq] at u
  rw [show 2*n+1+(2*a+1) = 2*(2*k+1) by omega,
    show 2*n+1+2*(2*a+1) = 2*(n+(2*a+1))+1 by omega,
    odd, even, odd, odd, ← eq] at v
  cases thueMorse n <;> cases thueMorse k <;> simp_all

private theorem odd_avoids (a : Nat) (h : Avoids (2*a+1)) : a = 0 := by
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with e | e
  · apply period
    intro i
    have u := adjacent a (2*i) h ⟨i + a/2, by omega⟩
    rw [show 2*i+(2*a+1) = 2*(i+a)+1 by omega, even, odd] at u
    simpa using u
  · have bad := period (a+1) (fun i => by
      have u := adjacent a (2*i+1) h ⟨i + a/2+1, by omega⟩
      rw [show 2*i+1+(2*a+1) = 2*(i+(a+1)) by omega, odd, even] at u
      simpa using u)
    omega

private theorem necessary (d : Nat) (h : Avoids d) : ∃ r : Nat, d = 2^r := by
  have hd : d ≠ 0 := by
    rintro rfl
    simpa using h 0
  obtain ⟨a, he | he⟩ : ∃ a, d = 2*a ∨ d = 2*a+1 := ⟨d/2, by omega⟩
  · obtain ⟨r, hr⟩ := necessary a (fun i => by
      have u := h (2*i)
      rwa [he, show 2*i+2*a = 2*(i+a) by omega, show 2*i+2*(2*a) = 2*(i+2*a) by omega,
        even, even, even] at u)
    exact ⟨r+1, by rw [Nat.pow_succ]; omega⟩
  · have := odd_avoids a (he ▸ h)
    exact ⟨0, by rw [Nat.pow_zero]; omega⟩
termination_by d
decreasing_by omega

theorem characterize (h : Nat) :
    (∀ x : Nat, thueMorse x ≠ thueMorse (x+h) ∨ thueMorse x ≠ thueMorse (x+2*h)) ↔
      ∃ r : Nat, h = 2^r := by
  refine ⟨necessary h, ?_⟩
  rintro ⟨r, rfl⟩
  exact shifts r

end Examples.Direct
