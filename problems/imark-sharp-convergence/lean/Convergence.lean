import Small
import SharpLarge
import Persistence

namespace IMark

/-- Across every positive starting multiple of six and every allowed seed,
all guessed values from offset 23 onward equal the true Grundy values. -/
theorem sharp_upper (k a b : Nat) (hk : 1 ≤ k)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3)
    (j : Nat) (hj : 23 ≤ j) :
    guess k a b j = G (6*k+j) := by
  have agreement : guess k a b 23 = G (6*k+23) ∧
      guess k a b 24 = G (6*k+24) ∧ guess k a b 25 = G (6*k+25) := by
    by_cases h : k < 648
    · exact ⟨Small.small_cert23 k a b 23 hk h ha₁ ha₂ hb₁ hb₂ (by decide) (by decide),
        Small.small_cert23 k a b 24 hk h ha₁ ha₂ hb₁ hb₂ (by decide) (by decide),
        Small.small_cert23 k a b 25 hk h ha₁ ha₂ hb₁ hb₂ (by decide) (by decide)⟩
    · exact large_sharp_cert k a b (by omega) ha₁ ha₂ hb₁ hb₂
  exact after_three k a b 23 agreement.1 agreement.2.1 agreement.2.2 j hj

/-- The 26-step upper bound proposed by Nivasch and Rubinstein. -/
theorem restricted_convergence (k a b : Nat) (hk : 1 ≤ k)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3)
    (j : Nat) (hj : 26 ≤ j) : guess k a b j = G (6*k+j) :=
  sharp_upper k a b hk ha₁ ha₂ hb₁ hb₂ j (by omega)

end IMark
