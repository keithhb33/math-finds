import Guess

namespace IMark

/-- A common length-three window determines every subsequent subtraction
input. Both sequences use the same true value for each division. -/
theorem after_three (k a b s : Nat)
    (h0 : guess k a b s = G (6*k+s))
    (h1 : guess k a b (s+1) = G (6*k+(s+1)))
    (h2 : guess k a b (s+2) = G (6*k+(s+2)))
    (j : Nat) (hj : s ≤ j) :
    guess k a b j = G (6*k+j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j = s
    · simpa [h] using h0
    by_cases h' : j = s+1
    · simpa [h'] using h1
    by_cases h'' : j = s+2
    · simpa [h''] using h2
    have ge : s+3 ≤ j := by omega
    rw [guess_rec k a b j (by omega), recurrence (6*k+j) (by omega)]
    rw [ih (j-1) (by omega) (by omega), ih (j-3) (by omega) (by omega)]
    simp only [show 6*k+j-1 = 6*k+(j-1) by omega,
      show 6*k+j-3 = 6*k+(j-3) by omega]

end IMark
