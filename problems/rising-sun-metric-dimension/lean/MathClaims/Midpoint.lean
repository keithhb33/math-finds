import MathClaims.RisingSun

namespace MathClaims.RisingSun

/-- Cycle vertices occupy even positions and caps occupy the intervening odd positions. -/
def midpointPos (n i : Nat) : Nat :=
  if i < n then 2 * i else 2 * (i - n) + 1

/-- Shorter arc between two positions on a circle of circumference m. -/
def arcGap (m p q : Nat) : Nat :=
  let a := max p q - min p q
  min a (m - a)

/-- The distance formula counts cycle steps and the endpoint cost of two distinct caps. -/
def midpointDistance (n i j : Nat) : Nat :=
  (arcGap (2 * n) (midpointPos n i) (midpointPos n j) + 1) / 2 +
    (if n ≤ i ∧ n ≤ j ∧ i ≠ j then 1 else 0)

end MathClaims.RisingSun
