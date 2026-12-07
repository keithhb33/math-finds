import MathClaims.Midpoint

/-! A step to a cycle vertex decreases the candidate graph distance by one
when it moves toward the landmark along the shorter arc. -/

namespace MathClaims.RisingSun

/-- Both arcs between two positions on an even circle have the same parity. -/
private theorem gap_parity {n p q : Nat} (hp : p < 2 * n) (hq : q < 2 * n) :
    arcGap (2 * n) p q % 2 = (p + q) % 2 := by
  simp only [arcGap, Nat.min_def, Nat.max_def]
  repeat' first | omega | split

private theorem position_inside {n i : Nat} (hi : i < n + (n - 1)) :
    midpointPos n i < 2 * n := by
  unfold midpointPos
  split <;> omega

/-- The shorter circle arc drops by two units from a cycle vertex and by one
unit from a cap. The cap surcharge accounts for the remaining half step. -/
theorem midpoint_step_reduces {n i j v : Nat} (_hn : 3 ≤ n)
    (hi : i < n + (n - 1)) (hj : j < n + (n - 1)) (hv : v < n) (hne : i ≠ j)
    (hstep : arcGap (2 * n) (midpointPos n i) (midpointPos n j) =
      arcGap (2 * n) (midpointPos n v) (midpointPos n j) + (if i < n then 2 else 1)) :
    midpointDistance n v j + 1 = midpointDistance n i j := by
  have hp := gap_parity (position_inside hi) (position_inside hj)
  unfold midpointDistance
  by_cases hic : i < n
  · simp only [if_pos hic] at hstep
    simp only [show ¬ n ≤ v by omega, show ¬ n ≤ i by omega, false_and, if_false, Nat.add_zero]
    omega
  · simp only [if_neg hic] at hstep
    by_cases hjc : j < n
    · have hpar : (midpointPos n i + midpointPos n j) % 2 = 1 := by
        simp only [midpointPos, if_neg hic, if_pos hjc]
        omega
      simp only [show ¬ n ≤ v by omega, show ¬ n ≤ j by omega, false_and, and_false, if_false, Nat.add_zero]
      omega
    · have hpar : (midpointPos n i + midpointPos n j) % 2 = 0 := by
        simp only [midpointPos, if_neg hic, if_neg hjc]
        omega
      have hcap : n ≤ i ∧ n ≤ j ∧ i ≠ j := ⟨by omega, by omega, hne⟩
      simp only [if_pos hcap, show ¬ n ≤ v by omega, false_and, if_false, Nat.add_zero]
      omega

end MathClaims.RisingSun
