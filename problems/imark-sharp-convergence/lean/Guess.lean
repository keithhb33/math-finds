import Game

namespace IMark

/-- A guessed sequence starts at `6*k` with values `(a,0,b)`, then uses
its own subtraction values and the genuine values at division followers. -/
def guess (k a b j : Nat) : Nat :=
  if j=0 then a else if j=1 then 0 else if h : j=2 then b else
    mex4 (guess k a b (j-1)) (guess k a b (j-3))
      (if (6*k+j)%2=0 then G ((6*k+j)/2) else 5)
      (if (6*k+j)%3=0 then G ((6*k+j)/3) else 5)
termination_by j
decreasing_by all_goals omega

theorem guess_rec (k a b j : Nat) (hj : 3 ≤ j) : guess k a b j =
    mex4 (guess k a b (j-1)) (guess k a b (j-3))
      (if (6*k+j)%2=0 then G ((6*k+j)/2) else 5)
      (if (6*k+j)%3=0 then G ((6*k+j)/3) else 5) := by
  rw [guess]; simp [show j≠0 by omega, show j≠1 by omega, show j≠2 by omega]

theorem guess_zero (k a b : Nat) : guess k a b 0 = a := by rw [guess]; rfl
theorem guess_one (k a b : Nat) : guess k a b 1 = 0 := by rw [guess]; rfl
theorem guess_two (k a b : Nat) : guess k a b 2 = b := by rw [guess]; rfl

end IMark
