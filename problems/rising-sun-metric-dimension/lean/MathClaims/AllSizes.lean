import MathClaims.Certificate
import MathClaims.RisingSunDistances
import MathClaims.OddCoordinates
import MathClaims.EvenCoordinates

namespace MathClaims.RisingSun

/-- Corrected Theorem 2 of Ali, Rahim and Ali: all rising suns with cycle
length at least three have metric dimension two. -/
theorem all_sizes_dimension_two (n : Nat) (hn : 3 ≤ n) : HasMetricDimension n 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · -- Even cycle: caps on (0, 1) and (k−1, k).
    have hk : 2 ≤ k := by omega
    let a : Vertex (2 * k) := ⟨2 * k, by omega⟩
    let b : Vertex (2 * k) := ⟨3 * k - 1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hval := congrArg Fin.val h
      simp only [a, b] at hval
      omega
    apply dimension_two_of_potentials hn a b hab
      (fun u => midpointDistance (2 * k) u.val a.val)
      (fun u => midpointDistance (2 * k) u.val b.val)
    · exact fun u => midpointDistance_correct hn u a
    · exact fun u => midpointDistance_correct hn u b
    · exact even_coordinates_injective k hk
  · -- Odd cycle: cycle vertex 0 and the cap on (k−1, k).
    have hk : 1 ≤ k := by omega
    let a : Vertex (2 * k + 1) := ⟨0, by omega⟩
    let b : Vertex (2 * k + 1) := ⟨(2 * k + 1) + (k - 1), by omega⟩
    have hab : a ≠ b := by
      intro h
      have hval := congrArg Fin.val h
      simp only [a, b] at hval
      omega
    apply dimension_two_of_potentials hn a b hab
      (fun u => midpointDistance (2 * k + 1) u.val a.val)
      (fun u => midpointDistance (2 * k + 1) u.val b.val)
    · exact fun u => midpointDistance_correct hn u a
    · exact fun u => midpointDistance_correct hn u b
    · exact odd_coordinates_injective k hk

end MathClaims.RisingSun
