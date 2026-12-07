import Convergence
import Witness

namespace IMark

/-- A uniform cutoff applies to all restricted seeds at every positive
multiple of six and to every subsequent offset. -/
def UniformCutoff (c : Nat) : Prop :=
  ∀ k a b : Nat, 1 ≤ k → 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 3 →
    ∀ j : Nat, c ≤ j → guess k a b j = G (6*k+j)

/-- Twenty-three is exactly the least uniform cutoff in the sense of the
published seed experiment. -/
theorem uniformCutoff_iff (c : Nat) : UniformCutoff c ↔ 23 ≤ c := by
  constructor
  · intro h
    by_cases bad : 23 ≤ c
    · exact bad
    have failed := h 23897 2 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) 22 (by omega)
    change guess 23897 2 2 22 = G 143404 at failed
    rw [Witness.failure_at_22.1, Witness.failure_at_22.2] at failed
    contradiction
  · intro hc k a b hk ha₁ ha₂ hb₁ hb₂ j hj
    exact sharp_upper k a b hk ha₁ ha₂ hb₁ hb₂ j (by omega)

end IMark
