import SharpCases1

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
private theorem circuit_6_4 (f9_982_2 f9_983_2 g12_1303_0 g12_1305_0 g12_1306_0 g12_1307_0 g12_1308_0 g12_1309_0 g12_1310_0 g12_1311_0 g12_1312_0 g12_1313_0 g18_1955_0 g18_1956_0 g18_1957_0 g18_1958_0 g18_1959_0 g18_1960_0 g18_1961_0 g18_1962_0 g18_1963_0 g18_1964_0 g18_1965_0 g18_1966_0 g18_1967_0 g18_1968_0 g18_1969_0 g36_3912_0 g36_3914_0 g36_3915_0 g36_3917_0 g36_3918_0 g36_3919_0 g36_3920_0 g36_3921_0 g36_3923_0 g36_3924_0 g36_3925_0 g36_3926_0 g36_3927_0 g36_3929_0 g36_3930_0 g36_3931_0 g36_3932_0 g36_3933_0 g36_3935_0 g36_3936_0 g36_3937_0 g36_3938_0 g36_3939_0 g4_436_0 g4_437_0 g6_653_0 g6_654_0 g6_655_0 g6_656_0 g9_979_0 g9_980_0 g9_981_0 g9_982_0 g9_983_0 g9_984_0 h6_0_0 h6_10_0 h6_11_0 h6_12_0 h6_13_0 h6_14_0 h6_15_0 h6_16_0 h6_17_0 h6_18_0 h6_19_0 h6_1_0 h6_20_0 h6_21_0 h6_22_0 h6_23_0 h6_24_0 h6_25_0 h6_2_0 h6_3_0 h6_4_0 h6_5_0 h6_6_0 h6_7_0 h6_8_0 h6_9_0 : BitVec 3)
    (h0 : g12_1303_0 = 0)
    (h1 : g12_1307_0 = 0)
    (h2 : g12_1309_0 = 0)
    (h3 : g12_1312_0 = 1 ∨ g12_1312_0 = 2 ∨ g12_1312_0 = 3)
    (h4 : g12_1313_0 = 0)
    (h5 : g18_1955_0 = 0)
    (h6 : g18_1957_0 = 0)
    (h7 : g18_1958_0 = 1 ∨ g18_1958_0 = 2)
    (h8 : g18_1959_0 = 1 ∨ g18_1959_0 = 2 ∨ g18_1959_0 = 3)
    (h9 : g18_1961_0 = 0)
    (h10 : g18_1963_0 = 0)
    (h11 : g18_1964_0 = 1 ∨ g18_1964_0 = 2)
    (h12 : g18_1965_0 = 1 ∨ g18_1965_0 = 2 ∨ g18_1965_0 = 3)
    (h13 : g18_1967_0 = 0)
    (h14 : g18_1968_0 = 1 ∨ g18_1968_0 = 2 ∨ g18_1968_0 = 3 ∨ g18_1968_0 = 4)
    (h15 : g18_1969_0 = 0)
    (h16 : g36_3917_0 = 0)
    (h17 : g36_3919_0 = 0)
    (h18 : g36_3923_0 = 0)
    (h19 : g36_3925_0 = 0)
    (h20 : g36_3929_0 = 0)
    (h21 : g36_3930_0 = 1 ∨ g36_3930_0 = 2 ∨ g36_3930_0 = 3 ∨ g36_3930_0 = 4)
    (h22 : g36_3931_0 = 0)
    (h23 : g36_3932_0 = 1 ∨ g36_3932_0 = 2)
    (h24 : g36_3935_0 = 0)
    (h25 : g36_3937_0 = 0)
    (h26 : g6_653_0 = 0)
    (h27 : g6_655_0 = 0)
    (h28 : g6_656_0 = 1 ∨ g6_656_0 = 2)
    (h29 : h6_0_0 = 1 ∨ h6_0_0 = 2 ∨ h6_0_0 = 3 ∨ h6_0_0 = 4)
    (h30 : h6_1_0 = 0)
    (h31 : h6_2_0 = 1 ∨ h6_2_0 = 2 ∨ h6_2_0 = 3)
    (h32 : g12_1306_0 = bmex g12_1305_0 g12_1303_0 g6_653_0 5)
    (h33 : g12_1308_0 = bmex g12_1307_0 g12_1305_0 g6_654_0 g4_436_0)
    (h34 : g12_1310_0 = bmex g12_1309_0 g12_1307_0 g6_655_0 5)
    (h35 : g12_1311_0 = bmex g12_1310_0 g12_1308_0 5 g4_437_0)
    (h36 : g12_1312_0 = bmex g12_1311_0 g12_1309_0 g6_656_0 5)
    (h37 : g18_1958_0 = bmex g18_1957_0 g18_1955_0 g9_979_0 5)
    (h38 : g18_1959_0 = bmex g18_1958_0 g18_1956_0 5 g6_653_0)
    (h39 : g18_1960_0 = bmex g18_1959_0 g18_1957_0 g9_980_0 5)
    (h40 : g18_1962_0 = bmex g18_1961_0 g18_1959_0 g9_981_0 g6_654_0)
    (h41 : g18_1964_0 = bmex g18_1963_0 g18_1961_0 g9_982_0 5)
    (h42 : g18_1965_0 = bmex g18_1964_0 g18_1962_0 5 g6_655_0)
    (h43 : g18_1966_0 = bmex g18_1965_0 g18_1963_0 g9_983_0 5)
    (h44 : g18_1968_0 = bmex g18_1967_0 g18_1965_0 g9_984_0 g6_656_0)
    (h45 : g36_3915_0 = bmex g36_3914_0 g36_3912_0 5 g12_1305_0)
    (h46 : g36_3918_0 = bmex g36_3917_0 g36_3915_0 g18_1959_0 g12_1306_0)
    (h47 : g36_3920_0 = bmex g36_3919_0 g36_3917_0 g18_1960_0 5)
    (h48 : g36_3921_0 = bmex g36_3920_0 g36_3918_0 5 g12_1307_0)
    (h49 : g36_3924_0 = bmex g36_3923_0 g36_3921_0 g18_1962_0 g12_1308_0)
    (h50 : g36_3926_0 = bmex g36_3925_0 g36_3923_0 g18_1963_0 5)
    (h51 : g36_3927_0 = bmex g36_3926_0 g36_3924_0 5 g12_1309_0)
    (h52 : g36_3930_0 = bmex g36_3929_0 g36_3927_0 g18_1965_0 g12_1310_0)
    (h53 : g36_3932_0 = bmex g36_3931_0 g36_3929_0 g18_1966_0 5)
    (h54 : g36_3933_0 = bmex g36_3932_0 g36_3930_0 5 g12_1311_0)
    (h55 : g36_3936_0 = bmex g36_3935_0 g36_3933_0 g18_1968_0 g12_1312_0)
    (h56 : g36_3938_0 = bmex g36_3937_0 g36_3935_0 g18_1969_0 5)
    (h57 : g36_3939_0 = bmex g36_3938_0 g36_3936_0 5 g12_1313_0)
    (h58 : g9_982_0 = bmex g9_981_0 g9_979_0 f9_982_2 5)
    (h59 : g9_983_0 = bmex g9_982_0 g9_980_0 f9_983_2 5)
    (h60 : h6_10_0 = bmex h6_9_0 h6_7_0 g18_1961_0 5)
    (h61 : h6_11_0 = bmex h6_10_0 h6_8_0 5 5)
    (h62 : h6_12_0 = bmex h6_11_0 h6_9_0 g18_1962_0 g12_1308_0)
    (h63 : h6_13_0 = bmex h6_12_0 h6_10_0 5 5)
    (h64 : h6_14_0 = bmex h6_13_0 h6_11_0 g18_1963_0 5)
    (h65 : h6_15_0 = bmex h6_14_0 h6_12_0 5 g12_1309_0)
    (h66 : h6_16_0 = bmex h6_15_0 h6_13_0 g18_1964_0 5)
    (h67 : h6_17_0 = bmex h6_16_0 h6_14_0 5 5)
    (h68 : h6_18_0 = bmex h6_17_0 h6_15_0 g18_1965_0 g12_1310_0)
    (h69 : h6_19_0 = bmex h6_18_0 h6_16_0 5 5)
    (h70 : h6_20_0 = bmex h6_19_0 h6_17_0 g18_1966_0 5)
    (h71 : h6_21_0 = bmex h6_20_0 h6_18_0 5 g12_1311_0)
    (h72 : h6_22_0 = bmex h6_21_0 h6_19_0 g18_1967_0 5)
    (h73 : h6_23_0 = bmex h6_22_0 h6_20_0 5 5)
    (h74 : h6_24_0 = bmex h6_23_0 h6_21_0 g18_1968_0 g12_1312_0)
    (h75 : h6_25_0 = bmex h6_24_0 h6_22_0 5 5)
    (h76 : h6_3_0 = bmex h6_2_0 h6_0_0 5 g12_1305_0)
    (h77 : h6_4_0 = bmex h6_3_0 h6_1_0 g18_1958_0 5)
    (h78 : h6_5_0 = bmex h6_4_0 h6_2_0 5 5)
    (h79 : h6_6_0 = bmex h6_5_0 h6_3_0 g18_1959_0 g12_1306_0)
    (h80 : h6_7_0 = bmex h6_6_0 h6_4_0 5 5)
    (h81 : h6_8_0 = bmex h6_7_0 h6_5_0 g18_1960_0 5)
    (h82 : h6_9_0 = bmex h6_8_0 h6_6_0 5 g12_1307_0)
    : h6_23_0 = g36_3935_0 ∧ h6_24_0 = g36_3936_0 ∧ h6_25_0 = g36_3937_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_6_4 (q k a b : Nat) (hk : k = 6*q+652)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 36*q+3912 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 36*q+3935 := by omega
  have hpos24 : 6*k+24 = 36*q+3936 := by omega
  have hpos25 : 6*k+25 = 36*q+3937 := by omega
  have h0 : (abv q 12 1303) = 0 :=
    affine_domain_union q 12 1303 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 1307) = 0 :=
    affine_domain_union q 12 1307 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 12 1309) = 0 :=
    affine_domain_union q 12 1309 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 12 1312) = 1 ∨ (abv q 12 1312) = 2 ∨ (abv q 12 1312) = 3 :=
    affine_domain_union q 12 1312 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h4 : (abv q 12 1313) = 0 :=
    affine_domain_union q 12 1313 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 18 1955) = 0 :=
    affine_domain_union q 18 1955 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 18 1957) = 0 :=
    affine_domain_union q 18 1957 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 18 1958) = 1 ∨ (abv q 18 1958) = 2 :=
    affine_domain_union q 18 1958 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h8 : (abv q 18 1959) = 1 ∨ (abv q 18 1959) = 2 ∨ (abv q 18 1959) = 3 :=
    affine_domain_union q 18 1959 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h9 : (abv q 18 1961) = 0 :=
    affine_domain_union q 18 1961 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 18 1963) = 0 :=
    affine_domain_union q 18 1963 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 18 1964) = 1 ∨ (abv q 18 1964) = 2 :=
    affine_domain_union q 18 1964 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h12 : (abv q 18 1965) = 1 ∨ (abv q 18 1965) = 2 ∨ (abv q 18 1965) = 3 :=
    affine_domain_union q 18 1965 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h13 : (abv q 18 1967) = 0 :=
    affine_domain_union q 18 1967 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 18 1968) = 1 ∨ (abv q 18 1968) = 2 ∨ (abv q 18 1968) = 3 ∨ (abv q 18 1968) = 4 :=
    affine_domain_union q 18 1968 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h15 : (abv q 18 1969) = 0 :=
    affine_domain_union q 18 1969 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 3917) = 0 :=
    affine_domain_union q 36 3917 (by decide) (fun x => x = 0) (by decide)
  have h17 : (abv q 36 3919) = 0 :=
    affine_domain_union q 36 3919 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 36 3923) = 0 :=
    affine_domain_union q 36 3923 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 36 3925) = 0 :=
    affine_domain_union q 36 3925 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 36 3929) = 0 :=
    affine_domain_union q 36 3929 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 36 3930) = 1 ∨ (abv q 36 3930) = 2 ∨ (abv q 36 3930) = 3 ∨ (abv q 36 3930) = 4 :=
    affine_domain_union q 36 3930 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h22 : (abv q 36 3931) = 0 :=
    affine_domain_union q 36 3931 (by decide) (fun x => x = 0) (by decide)
  have h23 : (abv q 36 3932) = 1 ∨ (abv q 36 3932) = 2 :=
    affine_domain_union q 36 3932 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h24 : (abv q 36 3935) = 0 :=
    affine_domain_union q 36 3935 (by decide) (fun x => x = 0) (by decide)
  have h25 : (abv q 36 3937) = 0 :=
    affine_domain_union q 36 3937 (by decide) (fun x => x = 0) (by decide)
  have h26 : (abv q 6 653) = 0 :=
    affine_domain_union q 6 653 (by decide) (fun x => x = 0) (by decide)
  have h27 : (abv q 6 655) = 0 :=
    affine_domain_union q 6 655 (by decide) (fun x => x = 0) (by decide)
  have h28 : (abv q 6 656) = 1 ∨ (abv q 6 656) = 2 :=
    affine_domain_union q 6 656 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h29 : (gbv k a b 0) = 1 ∨ (gbv k a b 0) = 2 ∨ (gbv k a b 0) = 3 ∨ (gbv k a b 0) = 4 :=
    seedA k a b ha₁ ha₂
  have h30 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h31 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h32 : (abv q 12 1306) = bmex (abv q 12 1305) (abv q 12 1303) (abv q 6 653) 5 :=
    affine_rec_loose q 12 1306 (by decide)
  have h33 : (abv q 12 1308) = bmex (abv q 12 1307) (abv q 12 1305) (abv q 6 654) (abv q 4 436) :=
    affine_rec_loose q 12 1308 (by decide)
  have h34 : (abv q 12 1310) = bmex (abv q 12 1309) (abv q 12 1307) (abv q 6 655) 5 :=
    affine_rec_loose q 12 1310 (by decide)
  have h35 : (abv q 12 1311) = bmex (abv q 12 1310) (abv q 12 1308) 5 (abv q 4 437) :=
    affine_rec_loose q 12 1311 (by decide)
  have h36 : (abv q 12 1312) = bmex (abv q 12 1311) (abv q 12 1309) (abv q 6 656) 5 :=
    affine_rec_loose q 12 1312 (by decide)
  have h37 : (abv q 18 1958) = bmex (abv q 18 1957) (abv q 18 1955) (abv q 9 979) 5 :=
    affine_rec_loose q 18 1958 (by decide)
  have h38 : (abv q 18 1959) = bmex (abv q 18 1958) (abv q 18 1956) 5 (abv q 6 653) :=
    affine_rec_loose q 18 1959 (by decide)
  have h39 : (abv q 18 1960) = bmex (abv q 18 1959) (abv q 18 1957) (abv q 9 980) 5 :=
    affine_rec_loose q 18 1960 (by decide)
  have h40 : (abv q 18 1962) = bmex (abv q 18 1961) (abv q 18 1959) (abv q 9 981) (abv q 6 654) :=
    affine_rec_loose q 18 1962 (by decide)
  have h41 : (abv q 18 1964) = bmex (abv q 18 1963) (abv q 18 1961) (abv q 9 982) 5 :=
    affine_rec_loose q 18 1964 (by decide)
  have h42 : (abv q 18 1965) = bmex (abv q 18 1964) (abv q 18 1962) 5 (abv q 6 655) :=
    affine_rec_loose q 18 1965 (by decide)
  have h43 : (abv q 18 1966) = bmex (abv q 18 1965) (abv q 18 1963) (abv q 9 983) 5 :=
    affine_rec_loose q 18 1966 (by decide)
  have h44 : (abv q 18 1968) = bmex (abv q 18 1967) (abv q 18 1965) (abv q 9 984) (abv q 6 656) :=
    affine_rec_loose q 18 1968 (by decide)
  have h45 : (abv q 36 3915) = bmex (abv q 36 3914) (abv q 36 3912) 5 (abv q 12 1305) :=
    affine_rec_loose q 36 3915 (by decide)
  have h46 : (abv q 36 3918) = bmex (abv q 36 3917) (abv q 36 3915) (abv q 18 1959) (abv q 12 1306) :=
    affine_rec_loose q 36 3918 (by decide)
  have h47 : (abv q 36 3920) = bmex (abv q 36 3919) (abv q 36 3917) (abv q 18 1960) 5 :=
    affine_rec_loose q 36 3920 (by decide)
  have h48 : (abv q 36 3921) = bmex (abv q 36 3920) (abv q 36 3918) 5 (abv q 12 1307) :=
    affine_rec_loose q 36 3921 (by decide)
  have h49 : (abv q 36 3924) = bmex (abv q 36 3923) (abv q 36 3921) (abv q 18 1962) (abv q 12 1308) :=
    affine_rec_loose q 36 3924 (by decide)
  have h50 : (abv q 36 3926) = bmex (abv q 36 3925) (abv q 36 3923) (abv q 18 1963) 5 :=
    affine_rec_loose q 36 3926 (by decide)
  have h51 : (abv q 36 3927) = bmex (abv q 36 3926) (abv q 36 3924) 5 (abv q 12 1309) :=
    affine_rec_loose q 36 3927 (by decide)
  have h52 : (abv q 36 3930) = bmex (abv q 36 3929) (abv q 36 3927) (abv q 18 1965) (abv q 12 1310) :=
    affine_rec_loose q 36 3930 (by decide)
  have h53 : (abv q 36 3932) = bmex (abv q 36 3931) (abv q 36 3929) (abv q 18 1966) 5 :=
    affine_rec_loose q 36 3932 (by decide)
  have h54 : (abv q 36 3933) = bmex (abv q 36 3932) (abv q 36 3930) 5 (abv q 12 1311) :=
    affine_rec_loose q 36 3933 (by decide)
  have h55 : (abv q 36 3936) = bmex (abv q 36 3935) (abv q 36 3933) (abv q 18 1968) (abv q 12 1312) :=
    affine_rec_loose q 36 3936 (by decide)
  have h56 : (abv q 36 3938) = bmex (abv q 36 3937) (abv q 36 3935) (abv q 18 1969) 5 :=
    affine_rec_loose q 36 3938 (by decide)
  have h57 : (abv q 36 3939) = bmex (abv q 36 3938) (abv q 36 3936) 5 (abv q 12 1313) :=
    affine_rec_loose q 36 3939 (by decide)
  have h58 : (abv q 9 982) = bmex (abv q 9 981) (abv q 9 979) (affineDivGuess q 9 982 2) 5 :=
    affine_rec_loose q 9 982 (by decide)
  have h59 : (abv q 9 983) = bmex (abv q 9 982) (abv q 9 980) (affineDivGuess q 9 983 2) 5 :=
    affine_rec_loose q 9 983 (by decide)
  have h60 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 18 1961) 5 :=
    guess_bv_rec q 36 3912 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 36 3912 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 18 1962) (abv q 12 1308) :=
    guess_bv_rec q 36 3912 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 36 3912 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 18 1963) 5 :=
    guess_bv_rec q 36 3912 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 12 1309) :=
    guess_bv_rec q 36 3912 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h66 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 18 1964) 5 :=
    guess_bv_rec q 36 3912 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h67 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 36 3912 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h68 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 18 1965) (abv q 12 1310) :=
    guess_bv_rec q 36 3912 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h69 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 36 3912 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h70 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 18 1966) 5 :=
    guess_bv_rec q 36 3912 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h71 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 12 1311) :=
    guess_bv_rec q 36 3912 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h72 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 18 1967) 5 :=
    guess_bv_rec q 36 3912 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h73 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 36 3912 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h74 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 18 1968) (abv q 12 1312) :=
    guess_bv_rec q 36 3912 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h75 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 36 3912 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h76 : (gbv k a b 3) = bmex (gbv k a b 2) (gbv k a b 0) 5 (abv q 12 1305) :=
    guess_bv_rec q 36 3912 k a b 3 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h77 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 18 1958) 5 :=
    guess_bv_rec q 36 3912 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h78 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 36 3912 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h79 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 18 1959) (abv q 12 1306) :=
    guess_bv_rec q 36 3912 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h80 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 36 3912 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h81 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 18 1960) 5 :=
    guess_bv_rec q 36 3912 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h82 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 12 1307) :=
    guess_bv_rec q 36 3912 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_6_4
    (affineDivGuess q 9 982 2) (affineDivGuess q 9 983 2) (abv q 12 1303) (abv q 12 1305) (abv q 12 1306)
    (abv q 12 1307) (abv q 12 1308) (abv q 12 1309) (abv q 12 1310) (abv q 12 1311)
    (abv q 12 1312) (abv q 12 1313) (abv q 18 1955) (abv q 18 1956) (abv q 18 1957)
    (abv q 18 1958) (abv q 18 1959) (abv q 18 1960) (abv q 18 1961) (abv q 18 1962)
    (abv q 18 1963) (abv q 18 1964) (abv q 18 1965) (abv q 18 1966) (abv q 18 1967)
    (abv q 18 1968) (abv q 18 1969) (abv q 36 3912) (abv q 36 3914) (abv q 36 3915)
    (abv q 36 3917) (abv q 36 3918) (abv q 36 3919) (abv q 36 3920) (abv q 36 3921)
    (abv q 36 3923) (abv q 36 3924) (abv q 36 3925) (abv q 36 3926) (abv q 36 3927)
    (abv q 36 3929) (abv q 36 3930) (abv q 36 3931) (abv q 36 3932) (abv q 36 3933)
    (abv q 36 3935) (abv q 36 3936) (abv q 36 3937) (abv q 36 3938) (abv q 36 3939)
    (abv q 4 436) (abv q 4 437) (abv q 6 653) (abv q 6 654) (abv q 6 655)
    (abv q 6 656) (abv q 9 979) (abv q 9 980) (abv q 9 981) (abv q 9 982)
    (abv q 9 983) (abv q 9 984) (gbv k a b 0) (gbv k a b 10) (gbv k a b 11)
    (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15) (gbv k a b 16)
    (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1) (gbv k a b 20)
    (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24) (gbv k a b 25)
    (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5) (gbv k a b 6)
    (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79
    h80 h81 h82
  have out23 := decode q 36 3935 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 36 3936 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 36 3937 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_12_1 (g12_647_0 g12_649_0 g12_650_0 g12_651_0 g12_652_0 g12_653_0 g18_975_0 g18_977_0 g18_978_0 g18_979_0 g24_1296_0 g24_1297_0 g24_1298_0 g24_1299_0 g24_1300_0 g24_1301_0 g24_1302_0 g24_1303_0 g24_1304_0 g24_1305_0 g24_1306_0 g24_1307_0 g36_1947_0 g36_1949_0 g36_1950_0 g36_1951_0 g36_1952_0 g36_1953_0 g36_1954_0 g36_1955_0 g36_1956_0 g36_1957_0 g36_1958_0 g36_1959_0 g36_1961_0 g6_325_0 g72_3894_0 g72_3896_0 g72_3897_0 g72_3899_0 g72_3900_0 g72_3901_0 g72_3902_0 g72_3903_0 g72_3905_0 g72_3906_0 g72_3907_0 g72_3908_0 g72_3909_0 g72_3911_0 g72_3912_0 g72_3913_0 g72_3914_0 g72_3915_0 g72_3917_0 g72_3918_0 g72_3919_0 g72_3920_0 g72_3921_0 g72_3922_0 g8_433_0 g8_435_0 h12_0_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_647_0 = 0)
    (h1 : g12_649_0 = 0)
    (h2 : g12_653_0 = 0)
    (h3 : g18_977_0 = 0)
    (h4 : g18_979_0 = 0)
    (h5 : g24_1297_0 = 0)
    (h6 : g24_1301_0 = 0)
    (h7 : g24_1303_0 = 0)
    (h8 : g24_1304_0 = 1 ∨ g24_1304_0 = 2)
    (h9 : g24_1305_0 = 0 ∨ g24_1305_0 = 1 ∨ g24_1305_0 = 2 ∨ g24_1305_0 = 3)
    (h10 : g24_1306_0 = 1 ∨ g24_1306_0 = 2 ∨ g24_1306_0 = 3)
    (h11 : g24_1307_0 = 0)
    (h12 : g36_1949_0 = 0)
    (h13 : g36_1951_0 = 0)
    (h14 : g36_1954_0 = 1 ∨ g36_1954_0 = 2 ∨ g36_1954_0 = 3)
    (h15 : g36_1955_0 = 0)
    (h16 : g36_1956_0 = 1 ∨ g36_1956_0 = 2 ∨ g36_1956_0 = 3 ∨ g36_1956_0 = 4)
    (h17 : g36_1957_0 = 0)
    (h18 : g36_1959_0 = 1 ∨ g36_1959_0 = 2 ∨ g36_1959_0 = 3)
    (h19 : g36_1961_0 = 0)
    (h20 : g6_325_0 = 0)
    (h21 : g72_3894_0 = 1 ∨ g72_3894_0 = 2 ∨ g72_3894_0 = 3 ∨ g72_3894_0 = 4)
    (h22 : g72_3896_0 = 1 ∨ g72_3896_0 = 2)
    (h23 : g72_3899_0 = 0)
    (h24 : g72_3901_0 = 0)
    (h25 : g72_3905_0 = 0)
    (h26 : g72_3907_0 = 0)
    (h27 : g72_3908_0 = 1 ∨ g72_3908_0 = 2)
    (h28 : g72_3911_0 = 0)
    (h29 : g72_3912_0 = 1 ∨ g72_3912_0 = 2 ∨ g72_3912_0 = 3 ∨ g72_3912_0 = 4)
    (h30 : g72_3913_0 = 0)
    (h31 : g72_3917_0 = 0)
    (h32 : g72_3918_0 = 1 ∨ g72_3918_0 = 2 ∨ g72_3918_0 = 3 ∨ g72_3918_0 = 4)
    (h33 : g72_3919_0 = 0)
    (h34 : h12_0_0 = 1 ∨ h12_0_0 = 2 ∨ h12_0_0 = 3 ∨ h12_0_0 = 4)
    (h35 : h12_1_0 = 0)
    (h36 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h37 : g12_650_0 = bmex g12_649_0 g12_647_0 g6_325_0 5)
    (h38 : g24_1299_0 = bmex g24_1298_0 g24_1296_0 5 g8_433_0)
    (h39 : g24_1300_0 = bmex g24_1299_0 g24_1297_0 g12_650_0 5)
    (h40 : g24_1305_0 = bmex g24_1304_0 g24_1302_0 5 g8_435_0)
    (h41 : g24_1306_0 = bmex g24_1305_0 g24_1303_0 g12_653_0 5)
    (h42 : g36_1950_0 = bmex g36_1949_0 g36_1947_0 g18_975_0 g12_650_0)
    (h43 : g36_1953_0 = bmex g36_1952_0 g36_1950_0 5 g12_651_0)
    (h44 : g36_1954_0 = bmex g36_1953_0 g36_1951_0 g18_977_0 5)
    (h45 : g36_1956_0 = bmex g36_1955_0 g36_1953_0 g18_978_0 g12_652_0)
    (h46 : g36_1958_0 = bmex g36_1957_0 g36_1955_0 g18_979_0 5)
    (h47 : g36_1959_0 = bmex g36_1958_0 g36_1956_0 5 g12_653_0)
    (h48 : g72_3897_0 = bmex g72_3896_0 g72_3894_0 5 g24_1299_0)
    (h49 : g72_3900_0 = bmex g72_3899_0 g72_3897_0 g36_1950_0 g24_1300_0)
    (h50 : g72_3902_0 = bmex g72_3901_0 g72_3899_0 g36_1951_0 5)
    (h51 : g72_3903_0 = bmex g72_3902_0 g72_3900_0 5 g24_1301_0)
    (h52 : g72_3906_0 = bmex g72_3905_0 g72_3903_0 g36_1953_0 g24_1302_0)
    (h53 : g72_3908_0 = bmex g72_3907_0 g72_3905_0 g36_1954_0 5)
    (h54 : g72_3909_0 = bmex g72_3908_0 g72_3906_0 5 g24_1303_0)
    (h55 : g72_3912_0 = bmex g72_3911_0 g72_3909_0 g36_1956_0 g24_1304_0)
    (h56 : g72_3914_0 = bmex g72_3913_0 g72_3911_0 g36_1957_0 5)
    (h57 : g72_3915_0 = bmex g72_3914_0 g72_3912_0 5 g24_1305_0)
    (h58 : g72_3918_0 = bmex g72_3917_0 g72_3915_0 g36_1959_0 g24_1306_0)
    (h59 : g72_3921_0 = bmex g72_3920_0 g72_3918_0 5 g24_1307_0)
    (h60 : g72_3922_0 = bmex g72_3921_0 g72_3919_0 g36_1961_0 5)
    (h61 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1952_0 5)
    (h62 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h63 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1953_0 g24_1302_0)
    (h64 : h12_13_0 = bmex h12_12_0 h12_10_0 5 5)
    (h65 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1954_0 5)
    (h66 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1303_0)
    (h67 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1955_0 5)
    (h68 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h69 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1956_0 g24_1304_0)
    (h70 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h71 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1957_0 5)
    (h72 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1305_0)
    (h73 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1958_0 5)
    (h74 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h75 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1959_0 g24_1306_0)
    (h76 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h77 : h12_3_0 = bmex h12_2_0 h12_0_0 5 g24_1299_0)
    (h78 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1949_0 5)
    (h79 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h80 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1950_0 g24_1300_0)
    (h81 : h12_7_0 = bmex h12_6_0 h12_4_0 5 5)
    (h82 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1951_0 5)
    (h83 : h12_9_0 = bmex h12_8_0 h12_6_0 5 g24_1301_0)
    : h12_23_0 = g72_3917_0 ∧ h12_24_0 = g72_3918_0 ∧ h12_25_0 = g72_3919_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_1 (q k a b : Nat) (hk : k = 12*q+649)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3894 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3917 := by omega
  have hpos24 : 6*k+24 = 72*q+3918 := by omega
  have hpos25 : 6*k+25 = 72*q+3919 := by omega
  have h0 : (abv q 12 647) = 0 :=
    affine_domain_union q 12 647 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 649) = 0 :=
    affine_domain_union q 12 649 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 12 653) = 0 :=
    affine_domain_union q 12 653 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 18 977) = 0 :=
    affine_domain_union q 18 977 (by decide) (fun x => x = 0) (by decide)
  have h4 : (abv q 18 979) = 0 :=
    affine_domain_union q 18 979 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 24 1297) = 0 :=
    affine_domain_union q 24 1297 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 24 1301) = 0 :=
    affine_domain_union q 24 1301 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 24 1303) = 0 :=
    affine_domain_union q 24 1303 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 24 1304) = 1 ∨ (abv q 24 1304) = 2 :=
    affine_domain_union q 24 1304 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h9 : (abv q 24 1305) = 0 ∨ (abv q 24 1305) = 1 ∨ (abv q 24 1305) = 2 ∨ (abv q 24 1305) = 3 :=
    affine_domain_union q 24 1305 (by decide) (fun x => x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h10 : (abv q 24 1306) = 1 ∨ (abv q 24 1306) = 2 ∨ (abv q 24 1306) = 3 :=
    affine_domain_union q 24 1306 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h11 : (abv q 24 1307) = 0 :=
    affine_domain_union q 24 1307 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 36 1949) = 0 :=
    affine_domain_union q 36 1949 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 36 1951) = 0 :=
    affine_domain_union q 36 1951 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 36 1954) = 1 ∨ (abv q 36 1954) = 2 ∨ (abv q 36 1954) = 3 :=
    affine_domain_union q 36 1954 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h15 : (abv q 36 1955) = 0 :=
    affine_domain_union q 36 1955 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 1956) = 1 ∨ (abv q 36 1956) = 2 ∨ (abv q 36 1956) = 3 ∨ (abv q 36 1956) = 4 :=
    affine_domain_union q 36 1956 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h17 : (abv q 36 1957) = 0 :=
    affine_domain_union q 36 1957 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 36 1959) = 1 ∨ (abv q 36 1959) = 2 ∨ (abv q 36 1959) = 3 :=
    affine_domain_union q 36 1959 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h19 : (abv q 36 1961) = 0 :=
    affine_domain_union q 36 1961 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 6 325) = 0 :=
    affine_domain_union q 6 325 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 72 3894) = 1 ∨ (abv q 72 3894) = 2 ∨ (abv q 72 3894) = 3 ∨ (abv q 72 3894) = 4 :=
    affine_domain_union q 72 3894 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h22 : (abv q 72 3896) = 1 ∨ (abv q 72 3896) = 2 :=
    affine_domain_union q 72 3896 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h23 : (abv q 72 3899) = 0 :=
    affine_domain_union q 72 3899 (by decide) (fun x => x = 0) (by decide)
  have h24 : (abv q 72 3901) = 0 :=
    affine_domain_union q 72 3901 (by decide) (fun x => x = 0) (by decide)
  have h25 : (abv q 72 3905) = 0 :=
    affine_domain_union q 72 3905 (by decide) (fun x => x = 0) (by decide)
  have h26 : (abv q 72 3907) = 0 :=
    affine_domain_union q 72 3907 (by decide) (fun x => x = 0) (by decide)
  have h27 : (abv q 72 3908) = 1 ∨ (abv q 72 3908) = 2 :=
    affine_domain_union q 72 3908 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h28 : (abv q 72 3911) = 0 :=
    affine_domain_union q 72 3911 (by decide) (fun x => x = 0) (by decide)
  have h29 : (abv q 72 3912) = 1 ∨ (abv q 72 3912) = 2 ∨ (abv q 72 3912) = 3 ∨ (abv q 72 3912) = 4 :=
    affine_domain_union q 72 3912 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h30 : (abv q 72 3913) = 0 :=
    affine_domain_union q 72 3913 (by decide) (fun x => x = 0) (by decide)
  have h31 : (abv q 72 3917) = 0 :=
    affine_domain_union q 72 3917 (by decide) (fun x => x = 0) (by decide)
  have h32 : (abv q 72 3918) = 1 ∨ (abv q 72 3918) = 2 ∨ (abv q 72 3918) = 3 ∨ (abv q 72 3918) = 4 :=
    affine_domain_union q 72 3918 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h33 : (abv q 72 3919) = 0 :=
    affine_domain_union q 72 3919 (by decide) (fun x => x = 0) (by decide)
  have h34 : (gbv k a b 0) = 1 ∨ (gbv k a b 0) = 2 ∨ (gbv k a b 0) = 3 ∨ (gbv k a b 0) = 4 :=
    seedA k a b ha₁ ha₂
  have h35 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h36 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h37 : (abv q 12 650) = bmex (abv q 12 649) (abv q 12 647) (abv q 6 325) 5 :=
    affine_rec_loose q 12 650 (by decide)
  have h38 : (abv q 24 1299) = bmex (abv q 24 1298) (abv q 24 1296) 5 (abv q 8 433) :=
    affine_rec_loose q 24 1299 (by decide)
  have h39 : (abv q 24 1300) = bmex (abv q 24 1299) (abv q 24 1297) (abv q 12 650) 5 :=
    affine_rec_loose q 24 1300 (by decide)
  have h40 : (abv q 24 1305) = bmex (abv q 24 1304) (abv q 24 1302) 5 (abv q 8 435) :=
    affine_rec_loose q 24 1305 (by decide)
  have h41 : (abv q 24 1306) = bmex (abv q 24 1305) (abv q 24 1303) (abv q 12 653) 5 :=
    affine_rec_loose q 24 1306 (by decide)
  have h42 : (abv q 36 1950) = bmex (abv q 36 1949) (abv q 36 1947) (abv q 18 975) (abv q 12 650) :=
    affine_rec_loose q 36 1950 (by decide)
  have h43 : (abv q 36 1953) = bmex (abv q 36 1952) (abv q 36 1950) 5 (abv q 12 651) :=
    affine_rec_loose q 36 1953 (by decide)
  have h44 : (abv q 36 1954) = bmex (abv q 36 1953) (abv q 36 1951) (abv q 18 977) 5 :=
    affine_rec_loose q 36 1954 (by decide)
  have h45 : (abv q 36 1956) = bmex (abv q 36 1955) (abv q 36 1953) (abv q 18 978) (abv q 12 652) :=
    affine_rec_loose q 36 1956 (by decide)
  have h46 : (abv q 36 1958) = bmex (abv q 36 1957) (abv q 36 1955) (abv q 18 979) 5 :=
    affine_rec_loose q 36 1958 (by decide)
  have h47 : (abv q 36 1959) = bmex (abv q 36 1958) (abv q 36 1956) 5 (abv q 12 653) :=
    affine_rec_loose q 36 1959 (by decide)
  have h48 : (abv q 72 3897) = bmex (abv q 72 3896) (abv q 72 3894) 5 (abv q 24 1299) :=
    affine_rec_loose q 72 3897 (by decide)
  have h49 : (abv q 72 3900) = bmex (abv q 72 3899) (abv q 72 3897) (abv q 36 1950) (abv q 24 1300) :=
    affine_rec_loose q 72 3900 (by decide)
  have h50 : (abv q 72 3902) = bmex (abv q 72 3901) (abv q 72 3899) (abv q 36 1951) 5 :=
    affine_rec_loose q 72 3902 (by decide)
  have h51 : (abv q 72 3903) = bmex (abv q 72 3902) (abv q 72 3900) 5 (abv q 24 1301) :=
    affine_rec_loose q 72 3903 (by decide)
  have h52 : (abv q 72 3906) = bmex (abv q 72 3905) (abv q 72 3903) (abv q 36 1953) (abv q 24 1302) :=
    affine_rec_loose q 72 3906 (by decide)
  have h53 : (abv q 72 3908) = bmex (abv q 72 3907) (abv q 72 3905) (abv q 36 1954) 5 :=
    affine_rec_loose q 72 3908 (by decide)
  have h54 : (abv q 72 3909) = bmex (abv q 72 3908) (abv q 72 3906) 5 (abv q 24 1303) :=
    affine_rec_loose q 72 3909 (by decide)
  have h55 : (abv q 72 3912) = bmex (abv q 72 3911) (abv q 72 3909) (abv q 36 1956) (abv q 24 1304) :=
    affine_rec_loose q 72 3912 (by decide)
  have h56 : (abv q 72 3914) = bmex (abv q 72 3913) (abv q 72 3911) (abv q 36 1957) 5 :=
    affine_rec_loose q 72 3914 (by decide)
  have h57 : (abv q 72 3915) = bmex (abv q 72 3914) (abv q 72 3912) 5 (abv q 24 1305) :=
    affine_rec_loose q 72 3915 (by decide)
  have h58 : (abv q 72 3918) = bmex (abv q 72 3917) (abv q 72 3915) (abv q 36 1959) (abv q 24 1306) :=
    affine_rec_loose q 72 3918 (by decide)
  have h59 : (abv q 72 3921) = bmex (abv q 72 3920) (abv q 72 3918) 5 (abv q 24 1307) :=
    affine_rec_loose q 72 3921 (by decide)
  have h60 : (abv q 72 3922) = bmex (abv q 72 3921) (abv q 72 3919) (abv q 36 1961) 5 :=
    affine_rec_loose q 72 3922 (by decide)
  have h61 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1952) 5 :=
    guess_bv_rec q 72 3894 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3894 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1953) (abv q 24 1302) :=
    guess_bv_rec q 72 3894 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 72 3894 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1954) 5 :=
    guess_bv_rec q 72 3894 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h66 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1303) :=
    guess_bv_rec q 72 3894 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h67 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1955) 5 :=
    guess_bv_rec q 72 3894 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h68 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3894 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h69 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1956) (abv q 24 1304) :=
    guess_bv_rec q 72 3894 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h70 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3894 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h71 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1957) 5 :=
    guess_bv_rec q 72 3894 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h72 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1305) :=
    guess_bv_rec q 72 3894 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h73 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1958) 5 :=
    guess_bv_rec q 72 3894 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h74 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3894 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h75 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1959) (abv q 24 1306) :=
    guess_bv_rec q 72 3894 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h76 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3894 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h77 : (gbv k a b 3) = bmex (gbv k a b 2) (gbv k a b 0) 5 (abv q 24 1299) :=
    guess_bv_rec q 72 3894 k a b 3 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h78 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1949) 5 :=
    guess_bv_rec q 72 3894 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h79 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3894 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h80 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1950) (abv q 24 1300) :=
    guess_bv_rec q 72 3894 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h81 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 72 3894 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h82 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1951) 5 :=
    guess_bv_rec q 72 3894 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h83 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 24 1301) :=
    guess_bv_rec q 72 3894 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_1
    (abv q 12 647) (abv q 12 649) (abv q 12 650) (abv q 12 651) (abv q 12 652)
    (abv q 12 653) (abv q 18 975) (abv q 18 977) (abv q 18 978) (abv q 18 979)
    (abv q 24 1296) (abv q 24 1297) (abv q 24 1298) (abv q 24 1299) (abv q 24 1300)
    (abv q 24 1301) (abv q 24 1302) (abv q 24 1303) (abv q 24 1304) (abv q 24 1305)
    (abv q 24 1306) (abv q 24 1307) (abv q 36 1947) (abv q 36 1949) (abv q 36 1950)
    (abv q 36 1951) (abv q 36 1952) (abv q 36 1953) (abv q 36 1954) (abv q 36 1955)
    (abv q 36 1956) (abv q 36 1957) (abv q 36 1958) (abv q 36 1959) (abv q 36 1961)
    (abv q 6 325) (abv q 72 3894) (abv q 72 3896) (abv q 72 3897) (abv q 72 3899)
    (abv q 72 3900) (abv q 72 3901) (abv q 72 3902) (abv q 72 3903) (abv q 72 3905)
    (abv q 72 3906) (abv q 72 3907) (abv q 72 3908) (abv q 72 3909) (abv q 72 3911)
    (abv q 72 3912) (abv q 72 3913) (abv q 72 3914) (abv q 72 3915) (abv q 72 3917)
    (abv q 72 3918) (abv q 72 3919) (abv q 72 3920) (abv q 72 3921) (abv q 72 3922)
    (abv q 8 433) (abv q 8 435) (gbv k a b 0) (gbv k a b 10) (gbv k a b 11)
    (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15) (gbv k a b 16)
    (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1) (gbv k a b 20)
    (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24) (gbv k a b 25)
    (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5) (gbv k a b 6)
    (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79
    h80 h81 h82 h83
  have out23 := decode q 72 3917 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3918 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3919 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_36_5 (g108_1961_0 g108_1962_0 g108_1963_0 g108_1964_0 g108_1965_0 g108_1966_0 g108_1967_0 g108_1968_0 g108_1969_0 g108_1970_0 g108_1971_0 g108_1973_0 g216_3930_0 g216_3932_0 g216_3933_0 g216_3935_0 g216_3936_0 g216_3937_0 g216_3938_0 g216_3939_0 g216_3941_0 g216_3942_0 g216_3943_0 g24_433_0 g24_437_0 g36_655_0 g36_656_0 g36_657_0 g54_984_0 g54_985_0 g72_1303_0 g72_1307_0 g72_1308_0 g72_1309_0 g72_1310_0 g72_1311_0 g72_1312_0 g72_1313_0 g72_1314_0 h36_10_0 h36_11_0 h36_12_0 h36_13_0 h36_14_0 h36_15_0 h36_16_0 h36_17_0 h36_18_0 h36_19_0 h36_1_0 h36_20_0 h36_21_0 h36_22_0 h36_23_0 h36_24_0 h36_25_0 h36_2_0 h36_3_0 h36_4_0 h36_5_0 h36_6_0 h36_7_0 h36_8_0 h36_9_0 : BitVec 3)
    (h0 : g108_1961_0 = 0)
    (h1 : g108_1963_0 = 0)
    (h2 : g108_1965_0 = 1 ∨ g108_1965_0 = 2 ∨ g108_1965_0 = 3)
    (h3 : g108_1966_0 = 1 ∨ g108_1966_0 = 2 ∨ g108_1966_0 = 3)
    (h4 : g108_1967_0 = 0)
    (h5 : g108_1968_0 = 1 ∨ g108_1968_0 = 2 ∨ g108_1968_0 = 3 ∨ g108_1968_0 = 4)
    (h6 : g108_1969_0 = 0)
    (h7 : g108_1973_0 = 0)
    (h8 : g216_3930_0 = 1 ∨ g216_3930_0 = 2 ∨ g216_3930_0 = 3 ∨ g216_3930_0 = 4)
    (h9 : g216_3932_0 = 1 ∨ g216_3932_0 = 2)
    (h10 : g216_3935_0 = 0)
    (h11 : g216_3937_0 = 0)
    (h12 : g216_3941_0 = 0)
    (h13 : g216_3943_0 = 0)
    (h14 : g24_433_0 = 0)
    (h15 : g24_437_0 = 0)
    (h16 : g36_655_0 = 0)
    (h17 : g36_656_0 = 1 ∨ g36_656_0 = 2)
    (h18 : g54_985_0 = 0)
    (h19 : g72_1303_0 = 0)
    (h20 : g72_1307_0 = 0)
    (h21 : g72_1309_0 = 0)
    (h22 : g72_1311_0 = 1 ∨ g72_1311_0 = 2 ∨ g72_1311_0 = 3)
    (h23 : g72_1313_0 = 0)
    (h24 : h36_1_0 = 0)
    (h25 : h36_2_0 = 1 ∨ h36_2_0 = 2 ∨ h36_2_0 = 3)
    (h26 : g108_1968_0 = bmex g108_1967_0 g108_1965_0 g54_984_0 g36_656_0)
    (h27 : g108_1970_0 = bmex g108_1969_0 g108_1967_0 g54_985_0 5)
    (h28 : g108_1971_0 = bmex g108_1970_0 g108_1968_0 5 g36_657_0)
    (h29 : g216_3933_0 = bmex g216_3932_0 g216_3930_0 5 g72_1311_0)
    (h30 : g216_3936_0 = bmex g216_3935_0 g216_3933_0 g108_1968_0 g72_1312_0)
    (h31 : g216_3938_0 = bmex g216_3937_0 g216_3935_0 g108_1969_0 5)
    (h32 : g216_3939_0 = bmex g216_3938_0 g216_3936_0 5 g72_1313_0)
    (h33 : g216_3942_0 = bmex g216_3941_0 g216_3939_0 g108_1971_0 g72_1314_0)
    (h34 : g72_1310_0 = bmex g72_1309_0 g72_1307_0 g36_655_0 5)
    (h35 : g72_1311_0 = bmex g72_1310_0 g72_1308_0 5 g24_437_0)
    (h36 : g72_1312_0 = bmex g72_1311_0 g72_1309_0 g36_656_0 5)
    (h37 : g72_1313_0 = bmex g72_1312_0 g72_1310_0 5 5)
    (h38 : h36_10_0 = bmex h36_9_0 h36_7_0 g108_1964_0 5)
    (h39 : h36_11_0 = bmex h36_10_0 h36_8_0 5 5)
    (h40 : h36_12_0 = bmex h36_11_0 h36_9_0 g108_1965_0 g72_1310_0)
    (h41 : h36_13_0 = bmex h36_12_0 h36_10_0 5 5)
    (h42 : h36_14_0 = bmex h36_13_0 h36_11_0 g108_1966_0 5)
    (h43 : h36_15_0 = bmex h36_14_0 h36_12_0 5 g72_1311_0)
    (h44 : h36_16_0 = bmex h36_15_0 h36_13_0 g108_1967_0 5)
    (h45 : h36_17_0 = bmex h36_16_0 h36_14_0 5 5)
    (h46 : h36_18_0 = bmex h36_17_0 h36_15_0 g108_1968_0 g72_1312_0)
    (h47 : h36_19_0 = bmex h36_18_0 h36_16_0 5 5)
    (h48 : h36_20_0 = bmex h36_19_0 h36_17_0 g108_1969_0 5)
    (h49 : h36_21_0 = bmex h36_20_0 h36_18_0 5 g72_1313_0)
    (h50 : h36_22_0 = bmex h36_21_0 h36_19_0 g108_1970_0 5)
    (h51 : h36_23_0 = bmex h36_22_0 h36_20_0 5 5)
    (h52 : h36_24_0 = bmex h36_23_0 h36_21_0 g108_1971_0 g72_1314_0)
    (h53 : h36_25_0 = bmex h36_24_0 h36_22_0 5 5)
    (h54 : h36_4_0 = bmex h36_3_0 h36_1_0 g108_1961_0 5)
    (h55 : h36_5_0 = bmex h36_4_0 h36_2_0 5 5)
    (h56 : h36_6_0 = bmex h36_5_0 h36_3_0 g108_1962_0 g72_1308_0)
    (h57 : h36_7_0 = bmex h36_6_0 h36_4_0 5 5)
    (h58 : h36_8_0 = bmex h36_7_0 h36_5_0 g108_1963_0 5)
    (h59 : h36_9_0 = bmex h36_8_0 h36_6_0 5 g72_1309_0)
    : h36_23_0 = g216_3941_0 ∧ h36_24_0 = g216_3942_0 ∧ h36_25_0 = g216_3943_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_36_5 (q k a b : Nat) (hk : k = 36*q+653)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 216*q+3918 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 216*q+3941 := by omega
  have hpos24 : 6*k+24 = 216*q+3942 := by omega
  have hpos25 : 6*k+25 = 216*q+3943 := by omega
  have h0 : (abv q 108 1961) = 0 :=
    affine_domain_union q 108 1961 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 108 1963) = 0 :=
    affine_domain_union q 108 1963 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 108 1965) = 1 ∨ (abv q 108 1965) = 2 ∨ (abv q 108 1965) = 3 :=
    affine_domain_union q 108 1965 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h3 : (abv q 108 1966) = 1 ∨ (abv q 108 1966) = 2 ∨ (abv q 108 1966) = 3 :=
    affine_domain_union q 108 1966 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h4 : (abv q 108 1967) = 0 :=
    affine_domain_union q 108 1967 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 108 1968) = 1 ∨ (abv q 108 1968) = 2 ∨ (abv q 108 1968) = 3 ∨ (abv q 108 1968) = 4 :=
    affine_domain_union q 108 1968 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h6 : (abv q 108 1969) = 0 :=
    affine_domain_union q 108 1969 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 108 1973) = 0 :=
    affine_domain_union q 108 1973 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 216 3930) = 1 ∨ (abv q 216 3930) = 2 ∨ (abv q 216 3930) = 3 ∨ (abv q 216 3930) = 4 :=
    affine_domain_union q 216 3930 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h9 : (abv q 216 3932) = 1 ∨ (abv q 216 3932) = 2 :=
    affine_domain_union q 216 3932 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h10 : (abv q 216 3935) = 0 :=
    affine_domain_union q 216 3935 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 216 3937) = 0 :=
    affine_domain_union q 216 3937 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 216 3941) = 0 :=
    affine_domain_union q 216 3941 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 216 3943) = 0 :=
    affine_domain_union q 216 3943 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 24 433) = 0 :=
    affine_domain_union q 24 433 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 24 437) = 0 :=
    affine_domain_union q 24 437 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 655) = 0 :=
    affine_domain_union q 36 655 (by decide) (fun x => x = 0) (by decide)
  have h17 : (abv q 36 656) = 1 ∨ (abv q 36 656) = 2 :=
    affine_domain_union q 36 656 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h18 : (abv q 54 985) = 0 :=
    affine_domain_union q 54 985 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 72 1303) = 0 :=
    affine_domain_union q 72 1303 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 72 1307) = 0 :=
    affine_domain_union q 72 1307 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 72 1309) = 0 :=
    affine_domain_union q 72 1309 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 1311) = 1 ∨ (abv q 72 1311) = 2 ∨ (abv q 72 1311) = 3 :=
    affine_domain_union q 72 1311 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h23 : (abv q 72 1313) = 0 :=
    affine_domain_union q 72 1313 (by decide) (fun x => x = 0) (by decide)
  have h24 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h25 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h26 : (abv q 108 1968) = bmex (abv q 108 1967) (abv q 108 1965) (abv q 54 984) (abv q 36 656) :=
    affine_rec_loose q 108 1968 (by decide)
  have h27 : (abv q 108 1970) = bmex (abv q 108 1969) (abv q 108 1967) (abv q 54 985) 5 :=
    affine_rec_loose q 108 1970 (by decide)
  have h28 : (abv q 108 1971) = bmex (abv q 108 1970) (abv q 108 1968) 5 (abv q 36 657) :=
    affine_rec_loose q 108 1971 (by decide)
  have h29 : (abv q 216 3933) = bmex (abv q 216 3932) (abv q 216 3930) 5 (abv q 72 1311) :=
    affine_rec_loose q 216 3933 (by decide)
  have h30 : (abv q 216 3936) = bmex (abv q 216 3935) (abv q 216 3933) (abv q 108 1968) (abv q 72 1312) :=
    affine_rec_loose q 216 3936 (by decide)
  have h31 : (abv q 216 3938) = bmex (abv q 216 3937) (abv q 216 3935) (abv q 108 1969) 5 :=
    affine_rec_loose q 216 3938 (by decide)
  have h32 : (abv q 216 3939) = bmex (abv q 216 3938) (abv q 216 3936) 5 (abv q 72 1313) :=
    affine_rec_loose q 216 3939 (by decide)
  have h33 : (abv q 216 3942) = bmex (abv q 216 3941) (abv q 216 3939) (abv q 108 1971) (abv q 72 1314) :=
    affine_rec_loose q 216 3942 (by decide)
  have h34 : (abv q 72 1310) = bmex (abv q 72 1309) (abv q 72 1307) (abv q 36 655) 5 :=
    affine_rec_loose q 72 1310 (by decide)
  have h35 : (abv q 72 1311) = bmex (abv q 72 1310) (abv q 72 1308) 5 (abv q 24 437) :=
    affine_rec_loose q 72 1311 (by decide)
  have h36 : (abv q 72 1312) = bmex (abv q 72 1311) (abv q 72 1309) (abv q 36 656) 5 :=
    affine_rec_loose q 72 1312 (by decide)
  have h37 : (abv q 72 1313) = bmex (abv q 72 1312) (abv q 72 1310) 5 5 :=
    affine_rec_loose q 72 1313 (by decide)
  have h38 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 108 1964) 5 :=
    guess_bv_rec q 216 3918 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h39 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 216 3918 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h40 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 108 1965) (abv q 72 1310) :=
    guess_bv_rec q 216 3918 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h41 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 216 3918 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h42 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 108 1966) 5 :=
    guess_bv_rec q 216 3918 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h43 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 72 1311) :=
    guess_bv_rec q 216 3918 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h44 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 108 1967) 5 :=
    guess_bv_rec q 216 3918 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h45 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 216 3918 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h46 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 108 1968) (abv q 72 1312) :=
    guess_bv_rec q 216 3918 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 216 3918 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 108 1969) 5 :=
    guess_bv_rec q 216 3918 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 72 1313) :=
    guess_bv_rec q 216 3918 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 108 1970) 5 :=
    guess_bv_rec q 216 3918 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 216 3918 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 108 1971) (abv q 72 1314) :=
    guess_bv_rec q 216 3918 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 216 3918 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 108 1961) 5 :=
    guess_bv_rec q 216 3918 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 216 3918 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 108 1962) (abv q 72 1308) :=
    guess_bv_rec q 216 3918 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 216 3918 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 108 1963) 5 :=
    guess_bv_rec q 216 3918 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 72 1309) :=
    guess_bv_rec q 216 3918 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_36_5
    (abv q 108 1961) (abv q 108 1962) (abv q 108 1963) (abv q 108 1964) (abv q 108 1965)
    (abv q 108 1966) (abv q 108 1967) (abv q 108 1968) (abv q 108 1969) (abv q 108 1970)
    (abv q 108 1971) (abv q 108 1973) (abv q 216 3930) (abv q 216 3932) (abv q 216 3933)
    (abv q 216 3935) (abv q 216 3936) (abv q 216 3937) (abv q 216 3938) (abv q 216 3939)
    (abv q 216 3941) (abv q 216 3942) (abv q 216 3943) (abv q 24 433) (abv q 24 437)
    (abv q 36 655) (abv q 36 656) (abv q 36 657) (abv q 54 984) (abv q 54 985)
    (abv q 72 1303) (abv q 72 1307) (abv q 72 1308) (abv q 72 1309) (abv q 72 1310)
    (abv q 72 1311) (abv q 72 1312) (abv q 72 1313) (abv q 72 1314) (gbv k a b 10)
    (gbv k a b 11) (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15)
    (gbv k a b 16) (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1)
    (gbv k a b 20) (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24)
    (gbv k a b 25) (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5)
    (gbv k a b 6) (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59
  have out23 := decode q 216 3941 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 216 3942 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 216 3943 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

end IMark
