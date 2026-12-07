import DivisorSquares.Sum

namespace DivisorSquares

/-- Repeatedly passing to a proper divisor gives a prime divisor. -/
private theorem exists_prime_factor (m : Nat) (hm : 2 ≤ m) :
    ∃ p, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl _⟩
    · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hnone
        apply hp
        refine ⟨hm, ?_⟩
        intro d hd
        by_cases h₁ : d = 1
        · exact Or.inl h₁
        · by_cases h₂ : d = m
          · exact Or.inr h₂
          · exact False.elim (hnone ⟨d, hd, h₁, h₂⟩)
      obtain ⟨d, hd, hd₁, hdm⟩ := hex
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- If no prime ≥ 5 divides m and neither 8 nor 27 divides m, its only
possible prime factors are 2 and 3, each with exponent at most two. -/
private theorem divides_thirty_six (m : Nat) (hm : 0 < m)
    (hs : ¬ ∃ p, IsPrime p ∧ 5 ≤ p ∧ p ∣ m)
    (h8 : ¬8 ∣ m) (h27 : ¬27 ∣ m) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 9 ∨
      m = 12 ∨ m = 18 ∨ m = 36 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m = 1
    · exact Or.inl h1
    · obtain ⟨p, hp, hpm⟩ := exists_prime_factor m (by omega)
      have hsmall : p < 5 := by
        apply Nat.lt_of_not_ge
        intro h
        exact hs ⟨p, hp, h, hpm⟩
      have hfour : p ≠ 4 := by
        rintro rfl
        have := hp.2 2 (by decide)
        omega
      have h23 : p = 2 ∨ p = 3 := by have := hp.1; omega
      obtain ⟨q, hq⟩ := hpm
      have hqm : q ∣ m := ⟨p, by rwa [Nat.mul_comm]⟩
      have hlt : q < m := by rcases h23 with rfl | rfl <;> omega
      have hqpos : 0 < q := by rcases h23 with rfl | rfl <;> omega
      have hsq : ¬ ∃ r, IsPrime r ∧ 5 ≤ r ∧ r ∣ q := by
        rintro ⟨r, hr, h5, hrq⟩
        exact hs ⟨r, hr, h5, Nat.dvd_trans hrq hqm⟩
      have hqr := ih q hlt hqpos hsq
        (fun hd => h8 (Nat.dvd_trans hd hqm))
        (fun hd => h27 (Nat.dvd_trans hd hqm))
      rcases h23 with rfl | rfl <;> omega

/-- Every integer greater than 9 gives a useful divisor witness or one of
the three exceptional inputs for the uniform construction. -/
theorem classify {m : Nat} (hm : 9 < m) :
    (∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p ∣ m) ∨
      8 ∣ m ∨ 27 ∣ m ∨ m = 12 ∨ m = 18 ∨ m = 36 := by
  by_cases h : ∃ p, IsPrime p ∧ 5 ≤ p ∧ p ∣ m
  · exact Or.inl h
  by_cases h8 : 8 ∣ m
  · exact Or.inr (Or.inl h8)
  by_cases h27 : 27 ∣ m
  · exact Or.inr (Or.inr (Or.inl h27))
  have := divides_thirty_six m (by omega) h h8 h27
  omega

end DivisorSquares
