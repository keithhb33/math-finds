import SharpCases1
import SharpCases2
import SharpCases3
import SharpCases4

namespace IMark

theorem large_sharp_cert (k a b : Nat) (hk : 648 ≤ k)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  by_cases h12_0 : (k-648)%12=0
  · exact sharp_progression_12_0 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h12_6 : (k-648)%12=6
  · exact sharp_progression_12_6 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h6_2 : (k-648)%6=2
  · exact sharp_progression_6_2 ((k-648)/6) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h6_4 : (k-648)%6=4
  · exact sharp_progression_6_4 ((k-648)/6) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h12_1 : (k-648)%12=1
  · exact sharp_progression_12_1 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h36_5 : (k-648)%36=5
  · exact sharp_progression_36_5 ((k-648)/36) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h36_17 : (k-648)%36=17
  · exact sharp_progression_36_17 ((k-648)/36) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h36_29 : (k-648)%36=29
  · exact sharp_progression_36_29 ((k-648)/36) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h12_9 : (k-648)%12=9
  · exact sharp_progression_12_9 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h12_3 : (k-648)%12=3
  · exact sharp_progression_12_3 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h12_7 : (k-648)%12=7
  · exact sharp_progression_12_7 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  by_cases h12_11 : (k-648)%12=11
  · exact sharp_progression_12_11 ((k-648)/12) k a b (by omega) ha₁ ha₂ hb₁ hb₂
  omega

end IMark
