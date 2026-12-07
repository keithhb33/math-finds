import SharpCases3

/-! Generated finite certificates for twelve infinite arithmetic progressions.
The variables of each Boolean implication are instantiated with values of the
actual Grundy sequence or the guessed recurrence. Regenerate with generate_lean.py. -/

namespace IMark

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem seedA (k a b : Nat) (h₁ : 1 ≤ a) (h₂ : a ≤ 4) :
    gbv k a b 0 = 1 ∨ gbv k a b 0 = 2 ∨ gbv k a b 0 = 3 ∨ gbv k a b 0 = 4 := by
  have h : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases h with h|h|h|h <;> subst a <;> simp [gbv, guess_zero]

private theorem seedB (k a b : Nat) (h₁ : 1 ≤ b) (h₂ : b ≤ 3) :
    gbv k a b 2 = 1 ∨ gbv k a b 2 = 2 ∨ gbv k a b 2 = 3 := by
  have h : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases h with h|h|h <;> subst b <;> simp [gbv, guess_two]

private theorem decode (q p c k a b j : Nat) (ha : a < 8) (hb : b < 8)
    (hx : 6*k+j=p*q+c) (h : gbv k a b j = abv q p c) :
    guess k a b j = G (6*k+j) := by
  have v := congrArg BitVec.toNat h
  unfold gbv abv at v
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2^3=8 by decide,
    Nat.mod_eq_of_lt (guess_lt_eight _ _ _ _ ha hb),
    Nat.mod_eq_of_lt (G_lt_eight _)] at v
  simpa only [hx] using v
private theorem circuit_12_3 (g12_653_0 g12_654_0 g12_655_0 g18_979_0 g18_980_0 g18_981_0 g24_1301_0 g24_1302_0 g24_1303_0 g24_1304_0 g24_1305_0 g24_1306_0 g24_1307_0 g24_1308_0 g24_1309_0 g24_1310_0 g36_1955_0 g36_1956_0 g36_1957_0 g36_1958_0 g36_1959_0 g36_1960_0 g36_1961_0 g36_1962_0 g36_1963_0 g36_1964_0 g36_1965_0 g36_1967_0 g72_3909_0 g72_3911_0 g72_3912_0 g72_3913_0 g72_3914_0 g72_3915_0 g72_3917_0 g72_3918_0 g72_3919_0 g72_3920_0 g72_3921_0 g72_3923_0 g72_3924_0 g72_3925_0 g72_3926_0 g72_3927_0 g72_3929_0 g72_3930_0 g72_3931_0 g8_435_0 g8_436_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_653_0 = 0)
    (h1 : g12_655_0 = 0)
    (h2 : g18_979_0 = 0)
    (h3 : g18_980_0 = 1 ∨ g18_980_0 = 2)
    (h4 : g24_1301_0 = 0)
    (h5 : g24_1303_0 = 0)
    (h6 : g24_1307_0 = 0)
    (h7 : g24_1308_0 = 1 ∨ g24_1308_0 = 2 ∨ g24_1308_0 = 3 ∨ g24_1308_0 = 4)
    (h8 : g24_1309_0 = 0)
    (h9 : g36_1955_0 = 0)
    (h10 : g36_1957_0 = 0)
    (h11 : g36_1959_0 = 1 ∨ g36_1959_0 = 2 ∨ g36_1959_0 = 3)
    (h12 : g36_1960_0 = 1 ∨ g36_1960_0 = 2 ∨ g36_1960_0 = 3)
    (h13 : g36_1961_0 = 0)
    (h14 : g36_1963_0 = 0)
    (h15 : g36_1964_0 = 1 ∨ g36_1964_0 = 2)
    (h16 : g36_1965_0 = 1 ∨ g36_1965_0 = 2 ∨ g36_1965_0 = 3)
    (h17 : g36_1967_0 = 0)
    (h18 : g72_3911_0 = 0)
    (h19 : g72_3912_0 = 1 ∨ g72_3912_0 = 2 ∨ g72_3912_0 = 3 ∨ g72_3912_0 = 4)
    (h20 : g72_3913_0 = 0)
    (h21 : g72_3917_0 = 0)
    (h22 : g72_3919_0 = 0)
    (h23 : g72_3920_0 = 1 ∨ g72_3920_0 = 2)
    (h24 : g72_3921_0 = 1 ∨ g72_3921_0 = 2 ∨ g72_3921_0 = 3)
    (h25 : g72_3923_0 = 0)
    (h26 : g72_3925_0 = 0)
    (h27 : g72_3927_0 = 1 ∨ g72_3927_0 = 2 ∨ g72_3927_0 = 3)
    (h28 : g72_3929_0 = 0)
    (h29 : g72_3930_0 = 1 ∨ g72_3930_0 = 2 ∨ g72_3930_0 = 3 ∨ g72_3930_0 = 4)
    (h30 : g72_3931_0 = 0)
    (h31 : h12_1_0 = 0)
    (h32 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h33 : g24_1305_0 = bmex g24_1304_0 g24_1302_0 5 g8_435_0)
    (h34 : g24_1306_0 = bmex g24_1305_0 g24_1303_0 g12_653_0 5)
    (h35 : g24_1308_0 = bmex g24_1307_0 g24_1305_0 g12_654_0 g8_436_0)
    (h36 : g24_1310_0 = bmex g24_1309_0 g24_1307_0 g12_655_0 5)
    (h37 : g36_1958_0 = bmex g36_1957_0 g36_1955_0 g18_979_0 5)
    (h38 : g36_1959_0 = bmex g36_1958_0 g36_1956_0 5 g12_653_0)
    (h39 : g36_1960_0 = bmex g36_1959_0 g36_1957_0 g18_980_0 5)
    (h40 : g36_1962_0 = bmex g36_1961_0 g36_1959_0 g18_981_0 g12_654_0)
    (h41 : g36_1965_0 = bmex g36_1964_0 g36_1962_0 5 g12_655_0)
    (h42 : g72_3912_0 = bmex g72_3911_0 g72_3909_0 g36_1956_0 g24_1304_0)
    (h43 : g72_3914_0 = bmex g72_3913_0 g72_3911_0 g36_1957_0 5)
    (h44 : g72_3915_0 = bmex g72_3914_0 g72_3912_0 5 g24_1305_0)
    (h45 : g72_3918_0 = bmex g72_3917_0 g72_3915_0 g36_1959_0 g24_1306_0)
    (h46 : g72_3920_0 = bmex g72_3919_0 g72_3917_0 g36_1960_0 5)
    (h47 : g72_3921_0 = bmex g72_3920_0 g72_3918_0 5 g24_1307_0)
    (h48 : g72_3924_0 = bmex g72_3923_0 g72_3921_0 g36_1962_0 g24_1308_0)
    (h49 : g72_3926_0 = bmex g72_3925_0 g72_3923_0 g36_1963_0 5)
    (h50 : g72_3927_0 = bmex g72_3926_0 g72_3924_0 5 g24_1309_0)
    (h51 : g72_3930_0 = bmex g72_3929_0 g72_3927_0 g36_1965_0 g24_1310_0)
    (h52 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1958_0 5)
    (h53 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h54 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1959_0 g24_1306_0)
    (h55 : h12_13_0 = bmex h12_12_0 h12_10_0 5 5)
    (h56 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1960_0 5)
    (h57 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1307_0)
    (h58 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1961_0 5)
    (h59 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h60 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1962_0 g24_1308_0)
    (h61 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h62 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1963_0 5)
    (h63 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1309_0)
    (h64 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1964_0 5)
    (h65 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h66 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1965_0 g24_1310_0)
    (h67 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h68 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1955_0 5)
    (h69 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h70 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1956_0 g24_1304_0)
    (h71 : h12_7_0 = bmex h12_6_0 h12_4_0 5 5)
    (h72 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1957_0 5)
    (h73 : h12_9_0 = bmex h12_8_0 h12_6_0 5 g24_1305_0)
    : h12_23_0 = g72_3929_0 ∧ h12_24_0 = g72_3930_0 ∧ h12_25_0 = g72_3931_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_3 (q k a b : Nat) (hk : k = 12*q+651)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3906 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3929 := by omega
  have hpos24 : 6*k+24 = 72*q+3930 := by omega
  have hpos25 : 6*k+25 = 72*q+3931 := by omega
  have h0 : (abv q 12 653) = 0 :=
    affine_domain_union q 12 653 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 655) = 0 :=
    affine_domain_union q 12 655 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 18 979) = 0 :=
    affine_domain_union q 18 979 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 18 980) = 1 ∨ (abv q 18 980) = 2 :=
    affine_domain_union q 18 980 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h4 : (abv q 24 1301) = 0 :=
    affine_domain_union q 24 1301 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 24 1303) = 0 :=
    affine_domain_union q 24 1303 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 24 1307) = 0 :=
    affine_domain_union q 24 1307 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 24 1308) = 1 ∨ (abv q 24 1308) = 2 ∨ (abv q 24 1308) = 3 ∨ (abv q 24 1308) = 4 :=
    affine_domain_union q 24 1308 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h8 : (abv q 24 1309) = 0 :=
    affine_domain_union q 24 1309 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 36 1955) = 0 :=
    affine_domain_union q 36 1955 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 36 1957) = 0 :=
    affine_domain_union q 36 1957 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 36 1959) = 1 ∨ (abv q 36 1959) = 2 ∨ (abv q 36 1959) = 3 :=
    affine_domain_union q 36 1959 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h12 : (abv q 36 1960) = 1 ∨ (abv q 36 1960) = 2 ∨ (abv q 36 1960) = 3 :=
    affine_domain_union q 36 1960 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h13 : (abv q 36 1961) = 0 :=
    affine_domain_union q 36 1961 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 36 1963) = 0 :=
    affine_domain_union q 36 1963 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 36 1964) = 1 ∨ (abv q 36 1964) = 2 :=
    affine_domain_union q 36 1964 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h16 : (abv q 36 1965) = 1 ∨ (abv q 36 1965) = 2 ∨ (abv q 36 1965) = 3 :=
    affine_domain_union q 36 1965 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h17 : (abv q 36 1967) = 0 :=
    affine_domain_union q 36 1967 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 72 3911) = 0 :=
    affine_domain_union q 72 3911 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 72 3912) = 1 ∨ (abv q 72 3912) = 2 ∨ (abv q 72 3912) = 3 ∨ (abv q 72 3912) = 4 :=
    affine_domain_union q 72 3912 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h20 : (abv q 72 3913) = 0 :=
    affine_domain_union q 72 3913 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 72 3917) = 0 :=
    affine_domain_union q 72 3917 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 3919) = 0 :=
    affine_domain_union q 72 3919 (by decide) (fun x => x = 0) (by decide)
  have h23 : (abv q 72 3920) = 1 ∨ (abv q 72 3920) = 2 :=
    affine_domain_union q 72 3920 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h24 : (abv q 72 3921) = 1 ∨ (abv q 72 3921) = 2 ∨ (abv q 72 3921) = 3 :=
    affine_domain_union q 72 3921 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h25 : (abv q 72 3923) = 0 :=
    affine_domain_union q 72 3923 (by decide) (fun x => x = 0) (by decide)
  have h26 : (abv q 72 3925) = 0 :=
    affine_domain_union q 72 3925 (by decide) (fun x => x = 0) (by decide)
  have h27 : (abv q 72 3927) = 1 ∨ (abv q 72 3927) = 2 ∨ (abv q 72 3927) = 3 :=
    affine_domain_union q 72 3927 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h28 : (abv q 72 3929) = 0 :=
    affine_domain_union q 72 3929 (by decide) (fun x => x = 0) (by decide)
  have h29 : (abv q 72 3930) = 1 ∨ (abv q 72 3930) = 2 ∨ (abv q 72 3930) = 3 ∨ (abv q 72 3930) = 4 :=
    affine_domain_union q 72 3930 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h30 : (abv q 72 3931) = 0 :=
    affine_domain_union q 72 3931 (by decide) (fun x => x = 0) (by decide)
  have h31 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h32 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h33 : (abv q 24 1305) = bmex (abv q 24 1304) (abv q 24 1302) 5 (abv q 8 435) :=
    affine_rec_loose q 24 1305 (by decide)
  have h34 : (abv q 24 1306) = bmex (abv q 24 1305) (abv q 24 1303) (abv q 12 653) 5 :=
    affine_rec_loose q 24 1306 (by decide)
  have h35 : (abv q 24 1308) = bmex (abv q 24 1307) (abv q 24 1305) (abv q 12 654) (abv q 8 436) :=
    affine_rec_loose q 24 1308 (by decide)
  have h36 : (abv q 24 1310) = bmex (abv q 24 1309) (abv q 24 1307) (abv q 12 655) 5 :=
    affine_rec_loose q 24 1310 (by decide)
  have h37 : (abv q 36 1958) = bmex (abv q 36 1957) (abv q 36 1955) (abv q 18 979) 5 :=
    affine_rec_loose q 36 1958 (by decide)
  have h38 : (abv q 36 1959) = bmex (abv q 36 1958) (abv q 36 1956) 5 (abv q 12 653) :=
    affine_rec_loose q 36 1959 (by decide)
  have h39 : (abv q 36 1960) = bmex (abv q 36 1959) (abv q 36 1957) (abv q 18 980) 5 :=
    affine_rec_loose q 36 1960 (by decide)
  have h40 : (abv q 36 1962) = bmex (abv q 36 1961) (abv q 36 1959) (abv q 18 981) (abv q 12 654) :=
    affine_rec_loose q 36 1962 (by decide)
  have h41 : (abv q 36 1965) = bmex (abv q 36 1964) (abv q 36 1962) 5 (abv q 12 655) :=
    affine_rec_loose q 36 1965 (by decide)
  have h42 : (abv q 72 3912) = bmex (abv q 72 3911) (abv q 72 3909) (abv q 36 1956) (abv q 24 1304) :=
    affine_rec_loose q 72 3912 (by decide)
  have h43 : (abv q 72 3914) = bmex (abv q 72 3913) (abv q 72 3911) (abv q 36 1957) 5 :=
    affine_rec_loose q 72 3914 (by decide)
  have h44 : (abv q 72 3915) = bmex (abv q 72 3914) (abv q 72 3912) 5 (abv q 24 1305) :=
    affine_rec_loose q 72 3915 (by decide)
  have h45 : (abv q 72 3918) = bmex (abv q 72 3917) (abv q 72 3915) (abv q 36 1959) (abv q 24 1306) :=
    affine_rec_loose q 72 3918 (by decide)
  have h46 : (abv q 72 3920) = bmex (abv q 72 3919) (abv q 72 3917) (abv q 36 1960) 5 :=
    affine_rec_loose q 72 3920 (by decide)
  have h47 : (abv q 72 3921) = bmex (abv q 72 3920) (abv q 72 3918) 5 (abv q 24 1307) :=
    affine_rec_loose q 72 3921 (by decide)
  have h48 : (abv q 72 3924) = bmex (abv q 72 3923) (abv q 72 3921) (abv q 36 1962) (abv q 24 1308) :=
    affine_rec_loose q 72 3924 (by decide)
  have h49 : (abv q 72 3926) = bmex (abv q 72 3925) (abv q 72 3923) (abv q 36 1963) 5 :=
    affine_rec_loose q 72 3926 (by decide)
  have h50 : (abv q 72 3927) = bmex (abv q 72 3926) (abv q 72 3924) 5 (abv q 24 1309) :=
    affine_rec_loose q 72 3927 (by decide)
  have h51 : (abv q 72 3930) = bmex (abv q 72 3929) (abv q 72 3927) (abv q 36 1965) (abv q 24 1310) :=
    affine_rec_loose q 72 3930 (by decide)
  have h52 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1958) 5 :=
    guess_bv_rec q 72 3906 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3906 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1959) (abv q 24 1306) :=
    guess_bv_rec q 72 3906 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 72 3906 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1960) 5 :=
    guess_bv_rec q 72 3906 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1307) :=
    guess_bv_rec q 72 3906 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1961) 5 :=
    guess_bv_rec q 72 3906 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3906 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1962) (abv q 24 1308) :=
    guess_bv_rec q 72 3906 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3906 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1963) 5 :=
    guess_bv_rec q 72 3906 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1309) :=
    guess_bv_rec q 72 3906 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1964) 5 :=
    guess_bv_rec q 72 3906 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3906 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h66 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1965) (abv q 24 1310) :=
    guess_bv_rec q 72 3906 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h67 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3906 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h68 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1955) 5 :=
    guess_bv_rec q 72 3906 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h69 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3906 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h70 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1956) (abv q 24 1304) :=
    guess_bv_rec q 72 3906 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h71 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 72 3906 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h72 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1957) 5 :=
    guess_bv_rec q 72 3906 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h73 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 24 1305) :=
    guess_bv_rec q 72 3906 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_3
    (abv q 12 653) (abv q 12 654) (abv q 12 655) (abv q 18 979) (abv q 18 980)
    (abv q 18 981) (abv q 24 1301) (abv q 24 1302) (abv q 24 1303) (abv q 24 1304)
    (abv q 24 1305) (abv q 24 1306) (abv q 24 1307) (abv q 24 1308) (abv q 24 1309)
    (abv q 24 1310) (abv q 36 1955) (abv q 36 1956) (abv q 36 1957) (abv q 36 1958)
    (abv q 36 1959) (abv q 36 1960) (abv q 36 1961) (abv q 36 1962) (abv q 36 1963)
    (abv q 36 1964) (abv q 36 1965) (abv q 36 1967) (abv q 72 3909) (abv q 72 3911)
    (abv q 72 3912) (abv q 72 3913) (abv q 72 3914) (abv q 72 3915) (abv q 72 3917)
    (abv q 72 3918) (abv q 72 3919) (abv q 72 3920) (abv q 72 3921) (abv q 72 3923)
    (abv q 72 3924) (abv q 72 3925) (abv q 72 3926) (abv q 72 3927) (abv q 72 3929)
    (abv q 72 3930) (abv q 72 3931) (abv q 8 435) (abv q 8 436) (gbv k a b 10)
    (gbv k a b 11) (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15)
    (gbv k a b 16) (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1)
    (gbv k a b 20) (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24)
    (gbv k a b 25) (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5)
    (gbv k a b 6) (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73
  have out23 := decode q 72 3929 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3930 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3931 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_12_7 (g12_654_0 g12_655_0 g12_656_0 g12_657_0 g12_658_0 g12_659_0 g18_984_0 g18_985_0 g18_986_0 g18_987_0 g24_1307_0 g24_1309_0 g24_1310_0 g24_1311_0 g24_1312_0 g24_1313_0 g24_1314_0 g24_1315_0 g24_1316_0 g24_1317_0 g24_1318_0 g24_1319_0 g36_1967_0 g36_1968_0 g36_1969_0 g36_1970_0 g36_1971_0 g36_1972_0 g36_1973_0 g36_1974_0 g36_1975_0 g36_1976_0 g36_1977_0 g36_1979_0 g4_219_0 g6_329_0 g72_3935_0 g72_3936_0 g72_3937_0 g72_3938_0 g72_3939_0 g72_3941_0 g72_3942_0 g72_3943_0 g72_3944_0 g72_3945_0 g72_3947_0 g72_3948_0 g72_3949_0 g72_3950_0 g72_3951_0 g72_3953_0 g72_3954_0 g72_3955_0 g8_438_0 g8_439_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_655_0 = 0)
    (h1 : g12_659_0 = 0)
    (h2 : g18_985_0 = 0)
    (h3 : g24_1307_0 = 0)
    (h4 : g24_1309_0 = 0)
    (h5 : g24_1313_0 = 0)
    (h6 : g24_1315_0 = 0)
    (h7 : g24_1316_0 = 1 ∨ g24_1316_0 = 2)
    (h8 : g24_1318_0 = 1 ∨ g24_1318_0 = 2 ∨ g24_1318_0 = 3)
    (h9 : g24_1319_0 = 0)
    (h10 : g36_1967_0 = 0)
    (h11 : g36_1968_0 = 1 ∨ g36_1968_0 = 2 ∨ g36_1968_0 = 3 ∨ g36_1968_0 = 4)
    (h12 : g36_1969_0 = 0)
    (h13 : g36_1972_0 = 1 ∨ g36_1972_0 = 2 ∨ g36_1972_0 = 3)
    (h14 : g36_1973_0 = 0)
    (h15 : g36_1975_0 = 0)
    (h16 : g36_1976_0 = 1 ∨ g36_1976_0 = 2)
    (h17 : g36_1979_0 = 0)
    (h18 : g6_329_0 = 0)
    (h19 : g72_3935_0 = 0)
    (h20 : g72_3937_0 = 0)
    (h21 : g72_3941_0 = 0)
    (h22 : g72_3943_0 = 0)
    (h23 : g72_3947_0 = 0)
    (h24 : g72_3948_0 = 1 ∨ g72_3948_0 = 2 ∨ g72_3948_0 = 3 ∨ g72_3948_0 = 4)
    (h25 : g72_3949_0 = 0)
    (h26 : g72_3953_0 = 0)
    (h27 : g72_3955_0 = 0)
    (h28 : h12_1_0 = 0)
    (h29 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h30 : g12_657_0 = bmex g12_656_0 g12_654_0 5 g4_219_0)
    (h31 : g12_658_0 = bmex g12_657_0 g12_655_0 g6_329_0 5)
    (h32 : g18_987_0 = bmex g18_986_0 g18_984_0 5 g6_329_0)
    (h33 : g24_1310_0 = bmex g24_1309_0 g24_1307_0 g12_655_0 5)
    (h34 : g24_1314_0 = bmex g24_1313_0 g24_1311_0 g12_657_0 g8_438_0)
    (h35 : g24_1316_0 = bmex g24_1315_0 g24_1313_0 g12_658_0 5)
    (h36 : g24_1317_0 = bmex g24_1316_0 g24_1314_0 5 g8_439_0)
    (h37 : g24_1318_0 = bmex g24_1317_0 g24_1315_0 g12_659_0 5)
    (h38 : g36_1970_0 = bmex g36_1969_0 g36_1967_0 g18_985_0 5)
    (h39 : g36_1971_0 = bmex g36_1970_0 g36_1968_0 5 g12_657_0)
    (h40 : g36_1972_0 = bmex g36_1971_0 g36_1969_0 g18_986_0 5)
    (h41 : g36_1974_0 = bmex g36_1973_0 g36_1971_0 g18_987_0 g12_658_0)
    (h42 : g72_3938_0 = bmex g72_3937_0 g72_3935_0 g36_1969_0 5)
    (h43 : g72_3939_0 = bmex g72_3938_0 g72_3936_0 5 g24_1313_0)
    (h44 : g72_3942_0 = bmex g72_3941_0 g72_3939_0 g36_1971_0 g24_1314_0)
    (h45 : g72_3944_0 = bmex g72_3943_0 g72_3941_0 g36_1972_0 5)
    (h46 : g72_3945_0 = bmex g72_3944_0 g72_3942_0 5 g24_1315_0)
    (h47 : g72_3948_0 = bmex g72_3947_0 g72_3945_0 g36_1974_0 g24_1316_0)
    (h48 : g72_3950_0 = bmex g72_3949_0 g72_3947_0 g36_1975_0 5)
    (h49 : g72_3951_0 = bmex g72_3950_0 g72_3948_0 5 g24_1317_0)
    (h50 : g72_3954_0 = bmex g72_3953_0 g72_3951_0 g36_1977_0 g24_1318_0)
    (h51 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1970_0 5)
    (h52 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h53 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1971_0 g24_1314_0)
    (h54 : h12_13_0 = bmex h12_12_0 h12_10_0 5 5)
    (h55 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1972_0 5)
    (h56 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1315_0)
    (h57 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1973_0 5)
    (h58 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h59 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1974_0 g24_1316_0)
    (h60 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h61 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1975_0 5)
    (h62 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1317_0)
    (h63 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1976_0 5)
    (h64 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h65 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1977_0 g24_1318_0)
    (h66 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h67 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1967_0 5)
    (h68 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h69 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1968_0 g24_1312_0)
    (h70 : h12_7_0 = bmex h12_6_0 h12_4_0 5 5)
    (h71 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1969_0 5)
    (h72 : h12_9_0 = bmex h12_8_0 h12_6_0 5 g24_1313_0)
    : h12_23_0 = g72_3953_0 ∧ h12_24_0 = g72_3954_0 ∧ h12_25_0 = g72_3955_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_7 (q k a b : Nat) (hk : k = 12*q+655)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3930 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3953 := by omega
  have hpos24 : 6*k+24 = 72*q+3954 := by omega
  have hpos25 : 6*k+25 = 72*q+3955 := by omega
  have h0 : (abv q 12 655) = 0 :=
    affine_domain_union q 12 655 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 659) = 0 :=
    affine_domain_union q 12 659 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 18 985) = 0 :=
    affine_domain_union q 18 985 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 24 1307) = 0 :=
    affine_domain_union q 24 1307 (by decide) (fun x => x = 0) (by decide)
  have h4 : (abv q 24 1309) = 0 :=
    affine_domain_union q 24 1309 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 24 1313) = 0 :=
    affine_domain_union q 24 1313 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 24 1315) = 0 :=
    affine_domain_union q 24 1315 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 24 1316) = 1 ∨ (abv q 24 1316) = 2 :=
    affine_domain_union q 24 1316 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h8 : (abv q 24 1318) = 1 ∨ (abv q 24 1318) = 2 ∨ (abv q 24 1318) = 3 :=
    affine_domain_union q 24 1318 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h9 : (abv q 24 1319) = 0 :=
    affine_domain_union q 24 1319 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 36 1967) = 0 :=
    affine_domain_union q 36 1967 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 36 1968) = 1 ∨ (abv q 36 1968) = 2 ∨ (abv q 36 1968) = 3 ∨ (abv q 36 1968) = 4 :=
    affine_domain_union q 36 1968 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h12 : (abv q 36 1969) = 0 :=
    affine_domain_union q 36 1969 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 36 1972) = 1 ∨ (abv q 36 1972) = 2 ∨ (abv q 36 1972) = 3 :=
    affine_domain_union q 36 1972 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h14 : (abv q 36 1973) = 0 :=
    affine_domain_union q 36 1973 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 36 1975) = 0 :=
    affine_domain_union q 36 1975 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 1976) = 1 ∨ (abv q 36 1976) = 2 :=
    affine_domain_union q 36 1976 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h17 : (abv q 36 1979) = 0 :=
    affine_domain_union q 36 1979 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 6 329) = 0 :=
    affine_domain_union q 6 329 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 72 3935) = 0 :=
    affine_domain_union q 72 3935 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 72 3937) = 0 :=
    affine_domain_union q 72 3937 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 72 3941) = 0 :=
    affine_domain_union q 72 3941 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 3943) = 0 :=
    affine_domain_union q 72 3943 (by decide) (fun x => x = 0) (by decide)
  have h23 : (abv q 72 3947) = 0 :=
    affine_domain_union q 72 3947 (by decide) (fun x => x = 0) (by decide)
  have h24 : (abv q 72 3948) = 1 ∨ (abv q 72 3948) = 2 ∨ (abv q 72 3948) = 3 ∨ (abv q 72 3948) = 4 :=
    affine_domain_union q 72 3948 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h25 : (abv q 72 3949) = 0 :=
    affine_domain_union q 72 3949 (by decide) (fun x => x = 0) (by decide)
  have h26 : (abv q 72 3953) = 0 :=
    affine_domain_union q 72 3953 (by decide) (fun x => x = 0) (by decide)
  have h27 : (abv q 72 3955) = 0 :=
    affine_domain_union q 72 3955 (by decide) (fun x => x = 0) (by decide)
  have h28 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h29 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h30 : (abv q 12 657) = bmex (abv q 12 656) (abv q 12 654) 5 (abv q 4 219) :=
    affine_rec_loose q 12 657 (by decide)
  have h31 : (abv q 12 658) = bmex (abv q 12 657) (abv q 12 655) (abv q 6 329) 5 :=
    affine_rec_loose q 12 658 (by decide)
  have h32 : (abv q 18 987) = bmex (abv q 18 986) (abv q 18 984) 5 (abv q 6 329) :=
    affine_rec_loose q 18 987 (by decide)
  have h33 : (abv q 24 1310) = bmex (abv q 24 1309) (abv q 24 1307) (abv q 12 655) 5 :=
    affine_rec_loose q 24 1310 (by decide)
  have h34 : (abv q 24 1314) = bmex (abv q 24 1313) (abv q 24 1311) (abv q 12 657) (abv q 8 438) :=
    affine_rec_loose q 24 1314 (by decide)
  have h35 : (abv q 24 1316) = bmex (abv q 24 1315) (abv q 24 1313) (abv q 12 658) 5 :=
    affine_rec_loose q 24 1316 (by decide)
  have h36 : (abv q 24 1317) = bmex (abv q 24 1316) (abv q 24 1314) 5 (abv q 8 439) :=
    affine_rec_loose q 24 1317 (by decide)
  have h37 : (abv q 24 1318) = bmex (abv q 24 1317) (abv q 24 1315) (abv q 12 659) 5 :=
    affine_rec_loose q 24 1318 (by decide)
  have h38 : (abv q 36 1970) = bmex (abv q 36 1969) (abv q 36 1967) (abv q 18 985) 5 :=
    affine_rec_loose q 36 1970 (by decide)
  have h39 : (abv q 36 1971) = bmex (abv q 36 1970) (abv q 36 1968) 5 (abv q 12 657) :=
    affine_rec_loose q 36 1971 (by decide)
  have h40 : (abv q 36 1972) = bmex (abv q 36 1971) (abv q 36 1969) (abv q 18 986) 5 :=
    affine_rec_loose q 36 1972 (by decide)
  have h41 : (abv q 36 1974) = bmex (abv q 36 1973) (abv q 36 1971) (abv q 18 987) (abv q 12 658) :=
    affine_rec_loose q 36 1974 (by decide)
  have h42 : (abv q 72 3938) = bmex (abv q 72 3937) (abv q 72 3935) (abv q 36 1969) 5 :=
    affine_rec_loose q 72 3938 (by decide)
  have h43 : (abv q 72 3939) = bmex (abv q 72 3938) (abv q 72 3936) 5 (abv q 24 1313) :=
    affine_rec_loose q 72 3939 (by decide)
  have h44 : (abv q 72 3942) = bmex (abv q 72 3941) (abv q 72 3939) (abv q 36 1971) (abv q 24 1314) :=
    affine_rec_loose q 72 3942 (by decide)
  have h45 : (abv q 72 3944) = bmex (abv q 72 3943) (abv q 72 3941) (abv q 36 1972) 5 :=
    affine_rec_loose q 72 3944 (by decide)
  have h46 : (abv q 72 3945) = bmex (abv q 72 3944) (abv q 72 3942) 5 (abv q 24 1315) :=
    affine_rec_loose q 72 3945 (by decide)
  have h47 : (abv q 72 3948) = bmex (abv q 72 3947) (abv q 72 3945) (abv q 36 1974) (abv q 24 1316) :=
    affine_rec_loose q 72 3948 (by decide)
  have h48 : (abv q 72 3950) = bmex (abv q 72 3949) (abv q 72 3947) (abv q 36 1975) 5 :=
    affine_rec_loose q 72 3950 (by decide)
  have h49 : (abv q 72 3951) = bmex (abv q 72 3950) (abv q 72 3948) 5 (abv q 24 1317) :=
    affine_rec_loose q 72 3951 (by decide)
  have h50 : (abv q 72 3954) = bmex (abv q 72 3953) (abv q 72 3951) (abv q 36 1977) (abv q 24 1318) :=
    affine_rec_loose q 72 3954 (by decide)
  have h51 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1970) 5 :=
    guess_bv_rec q 72 3930 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3930 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1971) (abv q 24 1314) :=
    guess_bv_rec q 72 3930 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 72 3930 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1972) 5 :=
    guess_bv_rec q 72 3930 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1315) :=
    guess_bv_rec q 72 3930 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1973) 5 :=
    guess_bv_rec q 72 3930 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3930 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1974) (abv q 24 1316) :=
    guess_bv_rec q 72 3930 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3930 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1975) 5 :=
    guess_bv_rec q 72 3930 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1317) :=
    guess_bv_rec q 72 3930 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1976) 5 :=
    guess_bv_rec q 72 3930 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3930 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1977) (abv q 24 1318) :=
    guess_bv_rec q 72 3930 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h66 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3930 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h67 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1967) 5 :=
    guess_bv_rec q 72 3930 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h68 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3930 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h69 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1968) (abv q 24 1312) :=
    guess_bv_rec q 72 3930 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h70 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 72 3930 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h71 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1969) 5 :=
    guess_bv_rec q 72 3930 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h72 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 24 1313) :=
    guess_bv_rec q 72 3930 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_7
    (abv q 12 654) (abv q 12 655) (abv q 12 656) (abv q 12 657) (abv q 12 658)
    (abv q 12 659) (abv q 18 984) (abv q 18 985) (abv q 18 986) (abv q 18 987)
    (abv q 24 1307) (abv q 24 1309) (abv q 24 1310) (abv q 24 1311) (abv q 24 1312)
    (abv q 24 1313) (abv q 24 1314) (abv q 24 1315) (abv q 24 1316) (abv q 24 1317)
    (abv q 24 1318) (abv q 24 1319) (abv q 36 1967) (abv q 36 1968) (abv q 36 1969)
    (abv q 36 1970) (abv q 36 1971) (abv q 36 1972) (abv q 36 1973) (abv q 36 1974)
    (abv q 36 1975) (abv q 36 1976) (abv q 36 1977) (abv q 36 1979) (abv q 4 219)
    (abv q 6 329) (abv q 72 3935) (abv q 72 3936) (abv q 72 3937) (abv q 72 3938)
    (abv q 72 3939) (abv q 72 3941) (abv q 72 3942) (abv q 72 3943) (abv q 72 3944)
    (abv q 72 3945) (abv q 72 3947) (abv q 72 3948) (abv q 72 3949) (abv q 72 3950)
    (abv q 72 3951) (abv q 72 3953) (abv q 72 3954) (abv q 72 3955) (abv q 8 438)
    (abv q 8 439) (gbv k a b 10) (gbv k a b 11) (gbv k a b 12) (gbv k a b 13)
    (gbv k a b 14) (gbv k a b 15) (gbv k a b 16) (gbv k a b 17) (gbv k a b 18)
    (gbv k a b 19) (gbv k a b 1) (gbv k a b 20) (gbv k a b 21) (gbv k a b 22)
    (gbv k a b 23) (gbv k a b 24) (gbv k a b 25) (gbv k a b 2) (gbv k a b 3)
    (gbv k a b 4) (gbv k a b 5) (gbv k a b 6) (gbv k a b 7) (gbv k a b 8)
    (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66 h67 h68 h69 h70 h71 h72
  have out23 := decode q 72 3953 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3954 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3955 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_12_11 (g12_659_0 g12_661_0 g12_662_0 g18_991_0 g18_993_0 g18_995_0 g24_1315_0 g24_1319_0 g24_1320_0 g24_1321_0 g24_1322_0 g24_1323_0 g24_1324_0 g24_1325_0 g24_1326_0 g24_1327_0 g36_1979_0 g36_1980_0 g36_1981_0 g36_1982_0 g36_1983_0 g36_1984_0 g36_1985_0 g36_1986_0 g36_1987_0 g36_1988_0 g36_1989_0 g36_1990_0 g36_1991_0 g6_331_0 g72_3959_0 g72_3961_0 g72_3962_0 g72_3966_0 g72_3968_0 g72_3969_0 g72_3971_0 g72_3972_0 g72_3973_0 g72_3974_0 g72_3975_0 g72_3977_0 g72_3978_0 g72_3979_0 g72_3980_0 g72_3981_0 g72_3982_0 g8_441_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_659_0 = 0)
    (h1 : g12_661_0 = 0)
    (h2 : g18_991_0 = 0)
    (h3 : g18_995_0 = 0)
    (h4 : g24_1315_0 = 0)
    (h5 : g24_1319_0 = 0)
    (h6 : g24_1321_0 = 0)
    (h7 : g24_1324_0 = 1 ∨ g24_1324_0 = 2 ∨ g24_1324_0 = 3)
    (h8 : g24_1325_0 = 0)
    (h9 : g24_1327_0 = 0)
    (h10 : g36_1979_0 = 0)
    (h11 : g36_1981_0 = 0)
    (h12 : g36_1985_0 = 0)
    (h13 : g36_1987_0 = 0)
    (h14 : g36_1991_0 = 0)
    (h15 : g6_331_0 = 0)
    (h16 : g72_3959_0 = 0)
    (h17 : g72_3961_0 = 0)
    (h18 : g72_3966_0 = 1 ∨ g72_3966_0 = 2 ∨ g72_3966_0 = 3 ∨ g72_3966_0 = 4)
    (h19 : g72_3968_0 = 1 ∨ g72_3968_0 = 2)
    (h20 : g72_3971_0 = 0)
    (h21 : g72_3973_0 = 0)
    (h22 : g72_3977_0 = 0)
    (h23 : g72_3979_0 = 0)
    (h24 : g72_3980_0 = 1 ∨ g72_3980_0 = 2)
    (h25 : g72_3981_0 = 1 ∨ g72_3981_0 = 2 ∨ g72_3981_0 = 3)
    (h26 : h12_1_0 = 0)
    (h27 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h28 : g12_662_0 = bmex g12_661_0 g12_659_0 g6_331_0 5)
    (h29 : g24_1322_0 = bmex g24_1321_0 g24_1319_0 g12_661_0 5)
    (h30 : g24_1323_0 = bmex g24_1322_0 g24_1320_0 5 g8_441_0)
    (h31 : g24_1324_0 = bmex g24_1323_0 g24_1321_0 g12_662_0 5)
    (h32 : g36_1982_0 = bmex g36_1981_0 g36_1979_0 g18_991_0 5)
    (h33 : g36_1983_0 = bmex g36_1982_0 g36_1980_0 5 g12_661_0)
    (h34 : g36_1986_0 = bmex g36_1985_0 g36_1983_0 g18_993_0 g12_662_0)
    (h35 : g36_1990_0 = bmex g36_1989_0 g36_1987_0 g18_995_0 5)
    (h36 : g72_3962_0 = bmex g72_3961_0 g72_3959_0 g36_1981_0 5)
    (h37 : g72_3969_0 = bmex g72_3968_0 g72_3966_0 5 g24_1323_0)
    (h38 : g72_3972_0 = bmex g72_3971_0 g72_3969_0 g36_1986_0 g24_1324_0)
    (h39 : g72_3974_0 = bmex g72_3973_0 g72_3971_0 g36_1987_0 5)
    (h40 : g72_3975_0 = bmex g72_3974_0 g72_3972_0 5 g24_1325_0)
    (h41 : g72_3978_0 = bmex g72_3977_0 g72_3975_0 g36_1989_0 g24_1326_0)
    (h42 : g72_3980_0 = bmex g72_3979_0 g72_3977_0 g36_1990_0 5)
    (h43 : g72_3981_0 = bmex g72_3980_0 g72_3978_0 5 g24_1327_0)
    (h44 : g72_3982_0 = bmex g72_3981_0 g72_3979_0 g36_1991_0 5)
    (h45 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1982_0 5)
    (h46 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h47 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1983_0 g24_1322_0)
    (h48 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1984_0 5)
    (h49 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1323_0)
    (h50 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1985_0 5)
    (h51 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h52 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1986_0 g24_1324_0)
    (h53 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h54 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1987_0 5)
    (h55 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1325_0)
    (h56 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1988_0 5)
    (h57 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h58 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1989_0 g24_1326_0)
    (h59 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h60 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1979_0 5)
    (h61 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h62 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1980_0 g24_1320_0)
    (h63 : h12_7_0 = bmex h12_6_0 h12_4_0 5 5)
    (h64 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1981_0 5)
    (h65 : h12_9_0 = bmex h12_8_0 h12_6_0 5 g24_1321_0)
    : h12_23_0 = g72_3977_0 ∧ h12_24_0 = g72_3978_0 ∧ h12_25_0 = g72_3979_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_11 (q k a b : Nat) (hk : k = 12*q+659)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3954 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3977 := by omega
  have hpos24 : 6*k+24 = 72*q+3978 := by omega
  have hpos25 : 6*k+25 = 72*q+3979 := by omega
  have h0 : (abv q 12 659) = 0 :=
    affine_domain_union q 12 659 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 661) = 0 :=
    affine_domain_union q 12 661 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 18 991) = 0 :=
    affine_domain_union q 18 991 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 18 995) = 0 :=
    affine_domain_union q 18 995 (by decide) (fun x => x = 0) (by decide)
  have h4 : (abv q 24 1315) = 0 :=
    affine_domain_union q 24 1315 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 24 1319) = 0 :=
    affine_domain_union q 24 1319 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 24 1321) = 0 :=
    affine_domain_union q 24 1321 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 24 1324) = 1 ∨ (abv q 24 1324) = 2 ∨ (abv q 24 1324) = 3 :=
    affine_domain_union q 24 1324 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h8 : (abv q 24 1325) = 0 :=
    affine_domain_union q 24 1325 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 24 1327) = 0 :=
    affine_domain_union q 24 1327 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 36 1979) = 0 :=
    affine_domain_union q 36 1979 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 36 1981) = 0 :=
    affine_domain_union q 36 1981 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 36 1985) = 0 :=
    affine_domain_union q 36 1985 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 36 1987) = 0 :=
    affine_domain_union q 36 1987 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 36 1991) = 0 :=
    affine_domain_union q 36 1991 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 6 331) = 0 :=
    affine_domain_union q 6 331 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 72 3959) = 0 :=
    affine_domain_union q 72 3959 (by decide) (fun x => x = 0) (by decide)
  have h17 : (abv q 72 3961) = 0 :=
    affine_domain_union q 72 3961 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 72 3966) = 1 ∨ (abv q 72 3966) = 2 ∨ (abv q 72 3966) = 3 ∨ (abv q 72 3966) = 4 :=
    affine_domain_union q 72 3966 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h19 : (abv q 72 3968) = 1 ∨ (abv q 72 3968) = 2 :=
    affine_domain_union q 72 3968 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h20 : (abv q 72 3971) = 0 :=
    affine_domain_union q 72 3971 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 72 3973) = 0 :=
    affine_domain_union q 72 3973 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 3977) = 0 :=
    affine_domain_union q 72 3977 (by decide) (fun x => x = 0) (by decide)
  have h23 : (abv q 72 3979) = 0 :=
    affine_domain_union q 72 3979 (by decide) (fun x => x = 0) (by decide)
  have h24 : (abv q 72 3980) = 1 ∨ (abv q 72 3980) = 2 :=
    affine_domain_union q 72 3980 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h25 : (abv q 72 3981) = 1 ∨ (abv q 72 3981) = 2 ∨ (abv q 72 3981) = 3 :=
    affine_domain_union q 72 3981 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h26 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h27 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h28 : (abv q 12 662) = bmex (abv q 12 661) (abv q 12 659) (abv q 6 331) 5 :=
    affine_rec_loose q 12 662 (by decide)
  have h29 : (abv q 24 1322) = bmex (abv q 24 1321) (abv q 24 1319) (abv q 12 661) 5 :=
    affine_rec_loose q 24 1322 (by decide)
  have h30 : (abv q 24 1323) = bmex (abv q 24 1322) (abv q 24 1320) 5 (abv q 8 441) :=
    affine_rec_loose q 24 1323 (by decide)
  have h31 : (abv q 24 1324) = bmex (abv q 24 1323) (abv q 24 1321) (abv q 12 662) 5 :=
    affine_rec_loose q 24 1324 (by decide)
  have h32 : (abv q 36 1982) = bmex (abv q 36 1981) (abv q 36 1979) (abv q 18 991) 5 :=
    affine_rec_loose q 36 1982 (by decide)
  have h33 : (abv q 36 1983) = bmex (abv q 36 1982) (abv q 36 1980) 5 (abv q 12 661) :=
    affine_rec_loose q 36 1983 (by decide)
  have h34 : (abv q 36 1986) = bmex (abv q 36 1985) (abv q 36 1983) (abv q 18 993) (abv q 12 662) :=
    affine_rec_loose q 36 1986 (by decide)
  have h35 : (abv q 36 1990) = bmex (abv q 36 1989) (abv q 36 1987) (abv q 18 995) 5 :=
    affine_rec_loose q 36 1990 (by decide)
  have h36 : (abv q 72 3962) = bmex (abv q 72 3961) (abv q 72 3959) (abv q 36 1981) 5 :=
    affine_rec_loose q 72 3962 (by decide)
  have h37 : (abv q 72 3969) = bmex (abv q 72 3968) (abv q 72 3966) 5 (abv q 24 1323) :=
    affine_rec_loose q 72 3969 (by decide)
  have h38 : (abv q 72 3972) = bmex (abv q 72 3971) (abv q 72 3969) (abv q 36 1986) (abv q 24 1324) :=
    affine_rec_loose q 72 3972 (by decide)
  have h39 : (abv q 72 3974) = bmex (abv q 72 3973) (abv q 72 3971) (abv q 36 1987) 5 :=
    affine_rec_loose q 72 3974 (by decide)
  have h40 : (abv q 72 3975) = bmex (abv q 72 3974) (abv q 72 3972) 5 (abv q 24 1325) :=
    affine_rec_loose q 72 3975 (by decide)
  have h41 : (abv q 72 3978) = bmex (abv q 72 3977) (abv q 72 3975) (abv q 36 1989) (abv q 24 1326) :=
    affine_rec_loose q 72 3978 (by decide)
  have h42 : (abv q 72 3980) = bmex (abv q 72 3979) (abv q 72 3977) (abv q 36 1990) 5 :=
    affine_rec_loose q 72 3980 (by decide)
  have h43 : (abv q 72 3981) = bmex (abv q 72 3980) (abv q 72 3978) 5 (abv q 24 1327) :=
    affine_rec_loose q 72 3981 (by decide)
  have h44 : (abv q 72 3982) = bmex (abv q 72 3981) (abv q 72 3979) (abv q 36 1991) 5 :=
    affine_rec_loose q 72 3982 (by decide)
  have h45 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1982) 5 :=
    guess_bv_rec q 72 3954 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h46 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3954 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1983) (abv q 24 1322) :=
    guess_bv_rec q 72 3954 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1984) 5 :=
    guess_bv_rec q 72 3954 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1323) :=
    guess_bv_rec q 72 3954 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1985) 5 :=
    guess_bv_rec q 72 3954 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3954 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1986) (abv q 24 1324) :=
    guess_bv_rec q 72 3954 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3954 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1987) 5 :=
    guess_bv_rec q 72 3954 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1325) :=
    guess_bv_rec q 72 3954 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1988) 5 :=
    guess_bv_rec q 72 3954 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3954 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1989) (abv q 24 1326) :=
    guess_bv_rec q 72 3954 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3954 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1979) 5 :=
    guess_bv_rec q 72 3954 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3954 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1980) (abv q 24 1320) :=
    guess_bv_rec q 72 3954 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 72 3954 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1981) 5 :=
    guess_bv_rec q 72 3954 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 24 1321) :=
    guess_bv_rec q 72 3954 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_11
    (abv q 12 659) (abv q 12 661) (abv q 12 662) (abv q 18 991) (abv q 18 993)
    (abv q 18 995) (abv q 24 1315) (abv q 24 1319) (abv q 24 1320) (abv q 24 1321)
    (abv q 24 1322) (abv q 24 1323) (abv q 24 1324) (abv q 24 1325) (abv q 24 1326)
    (abv q 24 1327) (abv q 36 1979) (abv q 36 1980) (abv q 36 1981) (abv q 36 1982)
    (abv q 36 1983) (abv q 36 1984) (abv q 36 1985) (abv q 36 1986) (abv q 36 1987)
    (abv q 36 1988) (abv q 36 1989) (abv q 36 1990) (abv q 36 1991) (abv q 6 331)
    (abv q 72 3959) (abv q 72 3961) (abv q 72 3962) (abv q 72 3966) (abv q 72 3968)
    (abv q 72 3969) (abv q 72 3971) (abv q 72 3972) (abv q 72 3973) (abv q 72 3974)
    (abv q 72 3975) (abv q 72 3977) (abv q 72 3978) (abv q 72 3979) (abv q 72 3980)
    (abv q 72 3981) (abv q 72 3982) (abv q 8 441) (gbv k a b 10) (gbv k a b 11)
    (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15) (gbv k a b 16)
    (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1) (gbv k a b 20)
    (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24) (gbv k a b 25)
    (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5) (gbv k a b 6)
    (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65
  have out23 := decode q 72 3977 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3978 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3979 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

end IMark
