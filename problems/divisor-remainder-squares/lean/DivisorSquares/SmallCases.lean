import DivisorSquares.Sum

namespace DivisorSquares

/-- Exhausting the 14-by-14 table checks every possible divisor parameter for
the exceptional inputs. All their sums are below nine and distinct from four. -/
private theorem exceptional_sums : ∀ x y : Fin 14,
    (x.val ≤ 6 ∨ x.val = 13) → y.val < x.val →
    remainderSum x.val y.val < 9 ∧ remainderSum x.val y.val ≠ 4 := by decide

/-- For the other six small inputs, an admissible parameter gives four. -/
private def witness : Nat → Nat
  | 7 | 11 => 4
  | 8 => 6
  | 9 => 5
  | _ => 8

private theorem small_witnesses : ∀ x : Fin 14, 7 ≤ x.val → x.val ≤ 12 →
    0 < witness x.val ∧ witness x.val < x.val ∧ remainderSum x.val (witness x.val) = 4 := by decide

/-- On the entire interval [2,13], precisely the six inputs 7 through 12
have a square remainder sum of at least four. -/
theorem small_square_iff {x : Nat} (hx : 2 ≤ x) (hx' : x ≤ 13) :
    HasSquare x ↔ (7 ≤ x ∧ x ≤ 12) := by
  constructor
  · rintro ⟨y, k, _, hy, hk, heq⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨hbound, hfour⟩ := exceptional_sums
      ⟨x, by omega⟩ ⟨y, by omega⟩ (by simp; omega) hy
    change remainderSum x y < 9 at hbound
    change remainderSum x y ≠ 4 at hfour
    by_cases h₂ : k = 2
    · exact hfour (by simpa [h₂] using heq)
    · have h₃ : 3 ≤ k := by omega
      have hsq := Nat.pow_le_pow_left h₃ 2
      omega
  · rintro ⟨h₇, h₁₂⟩
    obtain ⟨hy0, hyx, h4⟩ := small_witnesses ⟨x, by omega⟩ h₇ h₁₂
    exact ⟨witness x, 2, hy0, hyx, by decide, h4⟩

end DivisorSquares
