import Std

/-! Sprague–Grundy values for i-Mark({1,3},{2,3}). `5` marks an unavailable
move. There are at most four moves, so the sentinel cannot alter their mex. -/
namespace IMark

/-- Least excluded value of four entries. An unavailable move is given value 5. -/
def mex4 (a b c d : Nat) : Nat :=
  let absent (v : Nat) := a != v && b != v && c != v && d != v
  if absent 0 then 0 else if absent 1 then 1 else if absent 2 then 2
  else if absent 3 then 3 else 4

/-- Normal play: subtraction is allowed if it stays nonnegative, division
only by an exact divisor of a positive pile. -/
def G (n : Nat) : Nat :=
  if hn : n = 0 then 0 else
    mex4 (G (n-1)) (if h : 3 ≤ n then G (n-3) else 5)
      (if n%2=0 then G (n/2) else 5) (if n%3=0 then G (n/3) else 5)
termination_by n
decreasing_by all_goals omega

theorem recurrence (n : Nat) (hn : 3 ≤ n) : G n =
    mex4 (G (n-1)) (G (n-3)) (if n%2=0 then G (n/2) else 5)
      (if n%3=0 then G (n/3) else 5) := by
  rw [G]; simp [show n ≠ 0 by omega, hn]

/-- The value ranges used by the finite synchronization certificate. -/
def allowed (n v : Nat) : Prop :=
  if n%6=1 ∨ n%6=5 then v=0
  else if n%6=2 then 1 ≤ v ∧ v ≤ 2
  else if n%6=4 then 1 ≤ v ∧ v ≤ 3
  else if n%6=0 then 1 ≤ v ∧ v ≤ 4
  else if n%18=9 then v ≤ 3 else 1 ≤ v ∧ v ≤ 3

instance (n v : Nat) : Decidable (allowed n v) := by unfold allowed; infer_instance

private theorem mex4_zero (a b c d : Nat) : mex4 a b c d = 0 ↔
    a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 := by
  simp only [mex4]
  repeat' split
  all_goals simp_all <;> omega

private theorem mex4_le_four (a b c d : Nat) : mex4 a b c d ≤ 4 := by
  simp only [mex4]
  repeat' split
  all_goals decide

private theorem mex4_le_three (a b c : Nat) : mex4 a b c 5 ≤ 3 := by
  simp only [mex4]
  repeat' split
  all_goals simp_all <;> omega

private theorem mex4_le_three_div (a b c : Nat) : mex4 a b 5 c ≤ 3 := by
  simp only [mex4]
  repeat' split
  all_goals simp_all <;> omega

private theorem mex4_le_two (a : Nat) : mex4 0 0 a 5 ≤ 2 := by
  simp only [mex4]
  repeat' split
  all_goals simp_all <;> omega

private theorem small_values : G 6 = 3 ∧ G 7 = 0 ∧ G 8 = 2 := by
  have g0 : G 0 = 0 := by rw [G]; rfl
  have g1 : G 1 = 1 := by rw [G]; change mex4 (G 0) 5 5 5 = 1; rw [g0]; decide
  have g2 : G 2 = 0 := by rw [G]; change mex4 (G 1) 5 (G 1) 5 = 0; rw [g1]; decide
  have g3 : G 3 = 2 := by rw [G]; change mex4 (G 2) (G 0) 5 (G 1) = 2; rw [g2, g0, g1]; decide
  have g4 : G 4 = 3 := by rw [G]; change mex4 (G 3) (G 1) (G 2) 5 = 3; rw [g3, g1, g2]; decide
  have g5 : G 5 = 1 := by rw [G]; change mex4 (G 4) (G 2) 5 5 = 1; rw [g4, g2]; decide
  have g6 : G 6 = 3 := by rw [G]; change mex4 (G 5) (G 3) (G 3) (G 2) = 3; rw [g5, g3, g2]; decide
  have g7 : G 7 = 0 := by rw [G]; change mex4 (G 6) (G 4) 5 5 = 0; rw [g6, g4]; decide
  have g8 : G 8 = 2 := by rw [G]; change mex4 (G 7) (G 5) (G 4) 5 = 2; rw [g7, g5, g4]; decide
  exact ⟨g6, g7, g8⟩

/-- A joint induction avoids making assumptions on the two divisible odd classes. -/
private theorem sign_pattern (n : Nat) (hn : 6 ≤ n) :
    (n%2=0 → 0 < G n) ∧ (n%6=1 ∨ n%6=5 → G n=0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 9
    · have h : n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases h with h | h | h <;> subst_vars <;> simp only [small_values.1, small_values.2.1, small_values.2.2] <;> decide
    · have ha := ih (n-1) (by omega) (by omega)
      have hb := ih (n-3) (by omega) (by omega)
      rw [recurrence n (by omega)]
      constructor
      · intro even
        have hz : G (n-1) = 0 ∨ G (n-3) = 0 := by
          by_cases h : (n-1)%6 = 1 ∨ (n-1)%6 = 5
          · exact Or.inl (ha.2 h)
          · exact Or.inr (hb.2 (by omega))
        have h := mex4_zero (G (n-1)) (G (n-3))
          (if n%2=0 then G (n/2) else 5) (if n%3=0 then G (n/3) else 5)
        omega
      · intro r
        have h2 : ¬ n%2=0 := by omega
        have h3 : ¬ n%3=0 := by omega
        simp only [if_neg h2, if_neg h3, mex4_zero]
        exact ⟨Nat.ne_of_gt (ha.1 (by omega)), Nat.ne_of_gt (hb.1 (by omega)), by decide, by decide⟩

/-- Inclusive ranges on every residue class once n≥18. -/
theorem bounds (n : Nat) (hn : 18 ≤ n) : allowed n (G n) := by
  have hr := recurrence n (by omega)
  have hs := sign_pattern n (by omega)
  unfold allowed
  split
  · rename_i h; exact hs.2 h
  split
  · rename_i h
    have ha := (sign_pattern (n-1) (by omega)).2 (by omega : (n-1)%6=1 ∨ (n-1)%6=5)
    have hb := (sign_pattern (n-3) (by omega)).2 (by omega : (n-3)%6=1 ∨ (n-3)%6=5)
    have h3 : ¬ n%3=0 := by omega
    exact ⟨hs.1 (by omega), by rw [hr, ha, hb, if_neg h3]; apply mex4_le_two⟩
  split
  · rename_i h
    have h3 : ¬ n%3=0 := by omega
    exact ⟨hs.1 (by omega), by rw [hr, if_neg h3]; apply mex4_le_three⟩
  split
  · exact ⟨hs.1 (by omega), by rw [hr]; apply mex4_le_four⟩
  have h2 : ¬ n%2=0 := by omega
  have upper : G n ≤ 3 := by rw [hr, if_neg h2]; apply mex4_le_three_div
  split
  · exact upper
  · have h3 : n%3=0 := by omega
    have hq : (n/3)%6=1 ∨ (n/3)%6=5 := by omega
    have hz := (sign_pattern (n/3) (by omega)).2 hq
    refine ⟨?_, upper⟩
    rw [hr, if_pos h3, hz]
    have h := mex4_zero (G (n-1)) (G (n-3)) (if n%2=0 then G (n/2) else 5) 0
    omega

end IMark
