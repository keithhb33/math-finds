import DivisorSquares.Classification
import DivisorSquares.Witnesses
import DivisorSquares.SmallCases

/-!
# Nontrivial square sums of divisor remainders

The construction yields one of the two fixed values 4 and 9 for every input
greater than thirteen. The requested square root is therefore always 2 or 3.
-/

namespace DivisorSquares

/-- Every integer `x > 13` has a positive smaller witness with sum 4 or 9. -/
theorem four_or_nine (x : Nat) (hx : 13 < x) : HasWitness x := by
  rcases classify (m := x - 4) (by omega) with ⟨p, hp, hp5, hdiv⟩ | h8 | h27 | h12 | h18 | h36
  · exact prime_case hp hp5 hdiv hx
  · exact eight_case hx h8
  · exact twenty_seven_case hx h27
  · exact finite_case (Or.inl (by omega))
  · exact finite_case (Or.inr (Or.inl (by omega)))
  · exact finite_case (Or.inr (Or.inr (by omega)))

/-- The conjecture in Mathematics Stack Exchange question 5152147. -/
theorem divisor_remainder_square (x : Nat) (hx : 13 < x) :
    ∃ y k : Nat, 0 < y ∧ y < x ∧ 2 ≤ k ∧ remainderSum x y = k ^ 2 :=
  (four_or_nine x hx).hasSquare

/-- On the source domain x ≥ 2, the exact exceptions are 2, 3, 4, 5, 6, 13. -/
theorem exact_range {x : Nat} (hx : 2 ≤ x) : HasSquare x ↔ 7 ≤ x ∧ x ≠ 13 := by
  by_cases h : 13 < x
  · exact ⟨fun _ => by omega, fun _ => divisor_remainder_square x h⟩
  · rw [small_square_iff hx (by omega)]
    omega

end DivisorSquares
