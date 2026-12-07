import DivisorSquares.Sum

/-!
# Witnesses for the smooth case

If eight or twenty-seven divides `x - 4`, all the remainders in the sum
are fixed. The only remaining inputs greater than thirteen are 16, 22, and 40.
-/

namespace DivisorSquares

/-- Modulo the divisors 1, 2, 4, 8, the remainders are 0, 0, 0, 4. -/
theorem eight_case {x : Nat} (hx : 13 < x) (h : 8 ∣ x - 4) : HasWitness x := by
  refine ⟨8, by decide, by omega, Or.inl ?_⟩
  change sumUpTo x 8 8 = 4
  simp +decide [sumUpTo]
  omega

/-- Modulo the divisors 1, 3, 9, 27, the remainders are 0, 1, 4, 4. -/
theorem twenty_seven_case {x : Nat} (hx : 13 < x) (h : 27 ∣ x - 4) : HasWitness x := by
  obtain ⟨q, hq⟩ := h
  have : 0 < q := by omega
  refine ⟨27, by decide, by omega, Or.inr ?_⟩
  change sumUpTo x 27 27 = 9
  simp +decide [sumUpTo]
  omega

/-- The remaining inputs admit the explicit witnesses 14, 10, and 38. -/
theorem finite_case {x : Nat} (h : x = 16 ∨ x = 22 ∨ x = 40) : HasWitness x := by
  rcases h with rfl | rfl | rfl
  · exact ⟨14, by decide, by decide, Or.inl (by decide)⟩
  · exact ⟨10, by decide, by decide, Or.inl (by decide)⟩
  · exact ⟨38, by decide, by decide, Or.inl (by decide)⟩

/-- Both values used in the construction are nontrivial squares. -/
theorem HasWitness.hasSquare {x : Nat} (h : HasWitness x) : HasSquare x := by
  obtain ⟨y, hy, hyx, hfour | hnine⟩ := h
  · exact ⟨y, 2, hy, hyx, by decide, hfour⟩
  · exact ⟨y, 3, hy, hyx, by decide, hnine⟩

end DivisorSquares
