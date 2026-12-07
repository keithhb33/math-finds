import Affine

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
private theorem circuit_12_0 (g12_647_0 g12_649_0 g12_650_0 g18_973_0 g18_975_0 g18_977_0 g18_979_0 g24_1295_0 g24_1296_0 g24_1297_0 g24_1298_0 g24_1299_0 g24_1300_0 g24_1301_0 g24_1302_0 g24_1303_0 g24_1304_0 g36_1943_0 g36_1945_0 g36_1946_0 g36_1947_0 g36_1948_0 g36_1949_0 g36_1950_0 g36_1951_0 g36_1952_0 g36_1953_0 g36_1954_0 g36_1955_0 g36_1956_0 g36_1957_0 g36_1958_0 g6_325_0 g72_3894_0 g72_3896_0 g72_3897_0 g72_3899_0 g72_3900_0 g72_3901_0 g72_3902_0 g72_3903_0 g72_3905_0 g72_3906_0 g72_3907_0 g72_3908_0 g72_3909_0 g72_3911_0 g72_3912_0 g72_3913_0 g72_3914_0 g8_433_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_647_0 = 0)
    (h1 : g12_649_0 = 0)
    (h2 : g18_973_0 = 0)
    (h3 : g18_977_0 = 0)
    (h4 : g18_979_0 = 0)
    (h5 : g24_1295_0 = 0)
    (h6 : g24_1297_0 = 0)
    (h7 : g24_1301_0 = 0)
    (h8 : g24_1303_0 = 0)
    (h9 : g36_1943_0 = 0)
    (h10 : g36_1945_0 = 0)
    (h11 : g36_1949_0 = 0)
    (h12 : g36_1951_0 = 0)
    (h13 : g36_1955_0 = 0)
    (h14 : g36_1957_0 = 0)
    (h15 : g6_325_0 = 0)
    (h16 : g72_3894_0 = 1 ∨ g72_3894_0 = 2 ∨ g72_3894_0 = 3 ∨ g72_3894_0 = 4)
    (h17 : g72_3896_0 = 1 ∨ g72_3896_0 = 2)
    (h18 : g72_3899_0 = 0)
    (h19 : g72_3901_0 = 0)
    (h20 : g72_3905_0 = 0)
    (h21 : g72_3907_0 = 0)
    (h22 : g72_3908_0 = 1 ∨ g72_3908_0 = 2)
    (h23 : g72_3909_0 = 1 ∨ g72_3909_0 = 2 ∨ g72_3909_0 = 3)
    (h24 : g72_3911_0 = 0)
    (h25 : g72_3912_0 = 1 ∨ g72_3912_0 = 2 ∨ g72_3912_0 = 3 ∨ g72_3912_0 = 4)
    (h26 : g72_3913_0 = 0)
    (h27 : h12_1_0 = 0)
    (h28 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h29 : g12_650_0 = bmex g12_649_0 g12_647_0 g6_325_0 5)
    (h30 : g24_1298_0 = bmex g24_1297_0 g24_1295_0 g12_649_0 5)
    (h31 : g24_1299_0 = bmex g24_1298_0 g24_1296_0 5 g8_433_0)
    (h32 : g24_1300_0 = bmex g24_1299_0 g24_1297_0 g12_650_0 5)
    (h33 : g36_1946_0 = bmex g36_1945_0 g36_1943_0 g18_973_0 5)
    (h34 : g36_1950_0 = bmex g36_1949_0 g36_1947_0 g18_975_0 g12_650_0)
    (h35 : g36_1954_0 = bmex g36_1953_0 g36_1951_0 g18_977_0 5)
    (h36 : g36_1958_0 = bmex g36_1957_0 g36_1955_0 g18_979_0 5)
    (h37 : g72_3897_0 = bmex g72_3896_0 g72_3894_0 5 g24_1299_0)
    (h38 : g72_3900_0 = bmex g72_3899_0 g72_3897_0 g36_1950_0 g24_1300_0)
    (h39 : g72_3902_0 = bmex g72_3901_0 g72_3899_0 g36_1951_0 5)
    (h40 : g72_3903_0 = bmex g72_3902_0 g72_3900_0 5 g24_1301_0)
    (h41 : g72_3906_0 = bmex g72_3905_0 g72_3903_0 g36_1953_0 g24_1302_0)
    (h42 : g72_3908_0 = bmex g72_3907_0 g72_3905_0 g36_1954_0 5)
    (h43 : g72_3909_0 = bmex g72_3908_0 g72_3906_0 5 g24_1303_0)
    (h44 : g72_3912_0 = bmex g72_3911_0 g72_3909_0 g36_1956_0 g24_1304_0)
    (h45 : g72_3914_0 = bmex g72_3913_0 g72_3911_0 g36_1957_0 5)
    (h46 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1949_0 5)
    (h47 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h48 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1950_0 g24_1300_0)
    (h49 : h12_13_0 = bmex h12_12_0 h12_10_0 5 5)
    (h50 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1951_0 5)
    (h51 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1301_0)
    (h52 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1952_0 5)
    (h53 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h54 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1953_0 g24_1302_0)
    (h55 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h56 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1954_0 5)
    (h57 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1303_0)
    (h58 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1955_0 5)
    (h59 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h60 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1956_0 g24_1304_0)
    (h61 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h62 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1946_0 5)
    (h63 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h64 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1947_0 g24_1298_0)
    (h65 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1948_0 5)
    (h66 : h12_9_0 = bmex h12_8_0 h12_6_0 5 g24_1299_0)
    : h12_23_0 = g72_3911_0 ∧ h12_24_0 = g72_3912_0 ∧ h12_25_0 = g72_3913_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_0 (q k a b : Nat) (hk : k = 12*q+648)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3888 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3911 := by omega
  have hpos24 : 6*k+24 = 72*q+3912 := by omega
  have hpos25 : 6*k+25 = 72*q+3913 := by omega
  have h0 : (abv q 12 647) = 0 :=
    affine_domain_union q 12 647 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 649) = 0 :=
    affine_domain_union q 12 649 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 18 973) = 0 :=
    affine_domain_union q 18 973 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 18 977) = 0 :=
    affine_domain_union q 18 977 (by decide) (fun x => x = 0) (by decide)
  have h4 : (abv q 18 979) = 0 :=
    affine_domain_union q 18 979 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 24 1295) = 0 :=
    affine_domain_union q 24 1295 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 24 1297) = 0 :=
    affine_domain_union q 24 1297 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 24 1301) = 0 :=
    affine_domain_union q 24 1301 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 24 1303) = 0 :=
    affine_domain_union q 24 1303 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 36 1943) = 0 :=
    affine_domain_union q 36 1943 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 36 1945) = 0 :=
    affine_domain_union q 36 1945 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 36 1949) = 0 :=
    affine_domain_union q 36 1949 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 36 1951) = 0 :=
    affine_domain_union q 36 1951 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 36 1955) = 0 :=
    affine_domain_union q 36 1955 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 36 1957) = 0 :=
    affine_domain_union q 36 1957 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 6 325) = 0 :=
    affine_domain_union q 6 325 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 72 3894) = 1 ∨ (abv q 72 3894) = 2 ∨ (abv q 72 3894) = 3 ∨ (abv q 72 3894) = 4 :=
    affine_domain_union q 72 3894 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h17 : (abv q 72 3896) = 1 ∨ (abv q 72 3896) = 2 :=
    affine_domain_union q 72 3896 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h18 : (abv q 72 3899) = 0 :=
    affine_domain_union q 72 3899 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 72 3901) = 0 :=
    affine_domain_union q 72 3901 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 72 3905) = 0 :=
    affine_domain_union q 72 3905 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 72 3907) = 0 :=
    affine_domain_union q 72 3907 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 3908) = 1 ∨ (abv q 72 3908) = 2 :=
    affine_domain_union q 72 3908 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h23 : (abv q 72 3909) = 1 ∨ (abv q 72 3909) = 2 ∨ (abv q 72 3909) = 3 :=
    affine_domain_union q 72 3909 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h24 : (abv q 72 3911) = 0 :=
    affine_domain_union q 72 3911 (by decide) (fun x => x = 0) (by decide)
  have h25 : (abv q 72 3912) = 1 ∨ (abv q 72 3912) = 2 ∨ (abv q 72 3912) = 3 ∨ (abv q 72 3912) = 4 :=
    affine_domain_union q 72 3912 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h26 : (abv q 72 3913) = 0 :=
    affine_domain_union q 72 3913 (by decide) (fun x => x = 0) (by decide)
  have h27 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h28 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h29 : (abv q 12 650) = bmex (abv q 12 649) (abv q 12 647) (abv q 6 325) 5 :=
    affine_rec_loose q 12 650 (by decide)
  have h30 : (abv q 24 1298) = bmex (abv q 24 1297) (abv q 24 1295) (abv q 12 649) 5 :=
    affine_rec_loose q 24 1298 (by decide)
  have h31 : (abv q 24 1299) = bmex (abv q 24 1298) (abv q 24 1296) 5 (abv q 8 433) :=
    affine_rec_loose q 24 1299 (by decide)
  have h32 : (abv q 24 1300) = bmex (abv q 24 1299) (abv q 24 1297) (abv q 12 650) 5 :=
    affine_rec_loose q 24 1300 (by decide)
  have h33 : (abv q 36 1946) = bmex (abv q 36 1945) (abv q 36 1943) (abv q 18 973) 5 :=
    affine_rec_loose q 36 1946 (by decide)
  have h34 : (abv q 36 1950) = bmex (abv q 36 1949) (abv q 36 1947) (abv q 18 975) (abv q 12 650) :=
    affine_rec_loose q 36 1950 (by decide)
  have h35 : (abv q 36 1954) = bmex (abv q 36 1953) (abv q 36 1951) (abv q 18 977) 5 :=
    affine_rec_loose q 36 1954 (by decide)
  have h36 : (abv q 36 1958) = bmex (abv q 36 1957) (abv q 36 1955) (abv q 18 979) 5 :=
    affine_rec_loose q 36 1958 (by decide)
  have h37 : (abv q 72 3897) = bmex (abv q 72 3896) (abv q 72 3894) 5 (abv q 24 1299) :=
    affine_rec_loose q 72 3897 (by decide)
  have h38 : (abv q 72 3900) = bmex (abv q 72 3899) (abv q 72 3897) (abv q 36 1950) (abv q 24 1300) :=
    affine_rec_loose q 72 3900 (by decide)
  have h39 : (abv q 72 3902) = bmex (abv q 72 3901) (abv q 72 3899) (abv q 36 1951) 5 :=
    affine_rec_loose q 72 3902 (by decide)
  have h40 : (abv q 72 3903) = bmex (abv q 72 3902) (abv q 72 3900) 5 (abv q 24 1301) :=
    affine_rec_loose q 72 3903 (by decide)
  have h41 : (abv q 72 3906) = bmex (abv q 72 3905) (abv q 72 3903) (abv q 36 1953) (abv q 24 1302) :=
    affine_rec_loose q 72 3906 (by decide)
  have h42 : (abv q 72 3908) = bmex (abv q 72 3907) (abv q 72 3905) (abv q 36 1954) 5 :=
    affine_rec_loose q 72 3908 (by decide)
  have h43 : (abv q 72 3909) = bmex (abv q 72 3908) (abv q 72 3906) 5 (abv q 24 1303) :=
    affine_rec_loose q 72 3909 (by decide)
  have h44 : (abv q 72 3912) = bmex (abv q 72 3911) (abv q 72 3909) (abv q 36 1956) (abv q 24 1304) :=
    affine_rec_loose q 72 3912 (by decide)
  have h45 : (abv q 72 3914) = bmex (abv q 72 3913) (abv q 72 3911) (abv q 36 1957) 5 :=
    affine_rec_loose q 72 3914 (by decide)
  have h46 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1949) 5 :=
    guess_bv_rec q 72 3888 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3888 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1950) (abv q 24 1300) :=
    guess_bv_rec q 72 3888 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 72 3888 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1951) 5 :=
    guess_bv_rec q 72 3888 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1301) :=
    guess_bv_rec q 72 3888 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1952) 5 :=
    guess_bv_rec q 72 3888 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3888 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1953) (abv q 24 1302) :=
    guess_bv_rec q 72 3888 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3888 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1954) 5 :=
    guess_bv_rec q 72 3888 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1303) :=
    guess_bv_rec q 72 3888 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1955) 5 :=
    guess_bv_rec q 72 3888 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3888 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1956) (abv q 24 1304) :=
    guess_bv_rec q 72 3888 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3888 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1946) 5 :=
    guess_bv_rec q 72 3888 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3888 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1947) (abv q 24 1298) :=
    guess_bv_rec q 72 3888 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1948) 5 :=
    guess_bv_rec q 72 3888 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h66 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 24 1299) :=
    guess_bv_rec q 72 3888 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_0
    (abv q 12 647) (abv q 12 649) (abv q 12 650) (abv q 18 973) (abv q 18 975)
    (abv q 18 977) (abv q 18 979) (abv q 24 1295) (abv q 24 1296) (abv q 24 1297)
    (abv q 24 1298) (abv q 24 1299) (abv q 24 1300) (abv q 24 1301) (abv q 24 1302)
    (abv q 24 1303) (abv q 24 1304) (abv q 36 1943) (abv q 36 1945) (abv q 36 1946)
    (abv q 36 1947) (abv q 36 1948) (abv q 36 1949) (abv q 36 1950) (abv q 36 1951)
    (abv q 36 1952) (abv q 36 1953) (abv q 36 1954) (abv q 36 1955) (abv q 36 1956)
    (abv q 36 1957) (abv q 36 1958) (abv q 6 325) (abv q 72 3894) (abv q 72 3896)
    (abv q 72 3897) (abv q 72 3899) (abv q 72 3900) (abv q 72 3901) (abv q 72 3902)
    (abv q 72 3903) (abv q 72 3905) (abv q 72 3906) (abv q 72 3907) (abv q 72 3908)
    (abv q 72 3909) (abv q 72 3911) (abv q 72 3912) (abv q 72 3913) (abv q 72 3914)
    (abv q 8 433) (gbv k a b 10) (gbv k a b 11) (gbv k a b 12) (gbv k a b 13)
    (gbv k a b 14) (gbv k a b 15) (gbv k a b 16) (gbv k a b 17) (gbv k a b 18)
    (gbv k a b 19) (gbv k a b 1) (gbv k a b 20) (gbv k a b 21) (gbv k a b 22)
    (gbv k a b 23) (gbv k a b 24) (gbv k a b 25) (gbv k a b 2) (gbv k a b 3)
    (gbv k a b 4) (gbv k a b 5) (gbv k a b 6) (gbv k a b 7) (gbv k a b 8)
    (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66
  have out23 := decode q 72 3911 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3912 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3913 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_12_6 (g12_654_0 g12_655_0 g12_656_0 g12_657_0 g12_658_0 g18_985_0 g18_986_0 g18_987_0 g18_988_0 g24_1307_0 g24_1309_0 g24_1310_0 g24_1311_0 g24_1312_0 g24_1313_0 g24_1314_0 g24_1315_0 g24_1316_0 g36_1964_0 g36_1965_0 g36_1966_0 g36_1967_0 g36_1968_0 g36_1969_0 g36_1970_0 g36_1971_0 g36_1972_0 g36_1973_0 g36_1974_0 g36_1975_0 g36_1976_0 g4_219_0 g6_329_0 g72_3935_0 g72_3936_0 g72_3937_0 g72_3938_0 g72_3939_0 g72_3941_0 g72_3942_0 g72_3943_0 g72_3944_0 g72_3945_0 g72_3947_0 g72_3948_0 g72_3949_0 g72_3950_0 g8_438_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_655_0 = 0)
    (h1 : g18_985_0 = 0)
    (h2 : g24_1307_0 = 0)
    (h3 : g24_1309_0 = 0)
    (h4 : g24_1313_0 = 0)
    (h5 : g24_1315_0 = 0)
    (h6 : g24_1316_0 = 1 ∨ g24_1316_0 = 2)
    (h7 : g36_1967_0 = 0)
    (h8 : g36_1968_0 = 1 ∨ g36_1968_0 = 2 ∨ g36_1968_0 = 3 ∨ g36_1968_0 = 4)
    (h9 : g36_1969_0 = 0)
    (h10 : g36_1973_0 = 0)
    (h11 : g36_1975_0 = 0)
    (h12 : g36_1976_0 = 1 ∨ g36_1976_0 = 2)
    (h13 : g6_329_0 = 0)
    (h14 : g72_3935_0 = 0)
    (h15 : g72_3937_0 = 0)
    (h16 : g72_3941_0 = 0)
    (h17 : g72_3943_0 = 0)
    (h18 : g72_3944_0 = 1 ∨ g72_3944_0 = 2)
    (h19 : g72_3947_0 = 0)
    (h20 : g72_3949_0 = 0)
    (h21 : h12_1_0 = 0)
    (h22 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h23 : g12_657_0 = bmex g12_656_0 g12_654_0 5 g4_219_0)
    (h24 : g12_658_0 = bmex g12_657_0 g12_655_0 g6_329_0 5)
    (h25 : g24_1310_0 = bmex g24_1309_0 g24_1307_0 g12_655_0 5)
    (h26 : g24_1314_0 = bmex g24_1313_0 g24_1311_0 g12_657_0 g8_438_0)
    (h27 : g24_1316_0 = bmex g24_1315_0 g24_1313_0 g12_658_0 5)
    (h28 : g36_1970_0 = bmex g36_1969_0 g36_1967_0 g18_985_0 5)
    (h29 : g36_1971_0 = bmex g36_1970_0 g36_1968_0 5 g12_657_0)
    (h30 : g36_1972_0 = bmex g36_1971_0 g36_1969_0 g18_986_0 5)
    (h31 : g36_1974_0 = bmex g36_1973_0 g36_1971_0 g18_987_0 g12_658_0)
    (h32 : g36_1976_0 = bmex g36_1975_0 g36_1973_0 g18_988_0 5)
    (h33 : g72_3938_0 = bmex g72_3937_0 g72_3935_0 g36_1969_0 5)
    (h34 : g72_3939_0 = bmex g72_3938_0 g72_3936_0 5 g24_1313_0)
    (h35 : g72_3942_0 = bmex g72_3941_0 g72_3939_0 g36_1971_0 g24_1314_0)
    (h36 : g72_3944_0 = bmex g72_3943_0 g72_3941_0 g36_1972_0 5)
    (h37 : g72_3945_0 = bmex g72_3944_0 g72_3942_0 5 g24_1315_0)
    (h38 : g72_3948_0 = bmex g72_3947_0 g72_3945_0 g36_1974_0 g24_1316_0)
    (h39 : g72_3950_0 = bmex g72_3949_0 g72_3947_0 g36_1975_0 5)
    (h40 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1967_0 5)
    (h41 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h42 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1968_0 g24_1312_0)
    (h43 : h12_13_0 = bmex h12_12_0 h12_10_0 5 5)
    (h44 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1969_0 5)
    (h45 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1313_0)
    (h46 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1970_0 5)
    (h47 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h48 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1971_0 g24_1314_0)
    (h49 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h50 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1972_0 5)
    (h51 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1315_0)
    (h52 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1973_0 5)
    (h53 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h54 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1974_0 g24_1316_0)
    (h55 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h56 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1964_0 5)
    (h57 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h58 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1965_0 g24_1310_0)
    (h59 : h12_7_0 = bmex h12_6_0 h12_4_0 5 5)
    (h60 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1966_0 5)
    : h12_23_0 = g72_3947_0 ∧ h12_24_0 = g72_3948_0 ∧ h12_25_0 = g72_3949_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_6 (q k a b : Nat) (hk : k = 12*q+654)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3924 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3947 := by omega
  have hpos24 : 6*k+24 = 72*q+3948 := by omega
  have hpos25 : 6*k+25 = 72*q+3949 := by omega
  have h0 : (abv q 12 655) = 0 :=
    affine_domain_union q 12 655 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 18 985) = 0 :=
    affine_domain_union q 18 985 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 24 1307) = 0 :=
    affine_domain_union q 24 1307 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 24 1309) = 0 :=
    affine_domain_union q 24 1309 (by decide) (fun x => x = 0) (by decide)
  have h4 : (abv q 24 1313) = 0 :=
    affine_domain_union q 24 1313 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 24 1315) = 0 :=
    affine_domain_union q 24 1315 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 24 1316) = 1 ∨ (abv q 24 1316) = 2 :=
    affine_domain_union q 24 1316 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h7 : (abv q 36 1967) = 0 :=
    affine_domain_union q 36 1967 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 36 1968) = 1 ∨ (abv q 36 1968) = 2 ∨ (abv q 36 1968) = 3 ∨ (abv q 36 1968) = 4 :=
    affine_domain_union q 36 1968 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h9 : (abv q 36 1969) = 0 :=
    affine_domain_union q 36 1969 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 36 1973) = 0 :=
    affine_domain_union q 36 1973 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 36 1975) = 0 :=
    affine_domain_union q 36 1975 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 36 1976) = 1 ∨ (abv q 36 1976) = 2 :=
    affine_domain_union q 36 1976 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h13 : (abv q 6 329) = 0 :=
    affine_domain_union q 6 329 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 72 3935) = 0 :=
    affine_domain_union q 72 3935 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 72 3937) = 0 :=
    affine_domain_union q 72 3937 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 72 3941) = 0 :=
    affine_domain_union q 72 3941 (by decide) (fun x => x = 0) (by decide)
  have h17 : (abv q 72 3943) = 0 :=
    affine_domain_union q 72 3943 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 72 3944) = 1 ∨ (abv q 72 3944) = 2 :=
    affine_domain_union q 72 3944 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h19 : (abv q 72 3947) = 0 :=
    affine_domain_union q 72 3947 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 72 3949) = 0 :=
    affine_domain_union q 72 3949 (by decide) (fun x => x = 0) (by decide)
  have h21 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h22 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h23 : (abv q 12 657) = bmex (abv q 12 656) (abv q 12 654) 5 (abv q 4 219) :=
    affine_rec_loose q 12 657 (by decide)
  have h24 : (abv q 12 658) = bmex (abv q 12 657) (abv q 12 655) (abv q 6 329) 5 :=
    affine_rec_loose q 12 658 (by decide)
  have h25 : (abv q 24 1310) = bmex (abv q 24 1309) (abv q 24 1307) (abv q 12 655) 5 :=
    affine_rec_loose q 24 1310 (by decide)
  have h26 : (abv q 24 1314) = bmex (abv q 24 1313) (abv q 24 1311) (abv q 12 657) (abv q 8 438) :=
    affine_rec_loose q 24 1314 (by decide)
  have h27 : (abv q 24 1316) = bmex (abv q 24 1315) (abv q 24 1313) (abv q 12 658) 5 :=
    affine_rec_loose q 24 1316 (by decide)
  have h28 : (abv q 36 1970) = bmex (abv q 36 1969) (abv q 36 1967) (abv q 18 985) 5 :=
    affine_rec_loose q 36 1970 (by decide)
  have h29 : (abv q 36 1971) = bmex (abv q 36 1970) (abv q 36 1968) 5 (abv q 12 657) :=
    affine_rec_loose q 36 1971 (by decide)
  have h30 : (abv q 36 1972) = bmex (abv q 36 1971) (abv q 36 1969) (abv q 18 986) 5 :=
    affine_rec_loose q 36 1972 (by decide)
  have h31 : (abv q 36 1974) = bmex (abv q 36 1973) (abv q 36 1971) (abv q 18 987) (abv q 12 658) :=
    affine_rec_loose q 36 1974 (by decide)
  have h32 : (abv q 36 1976) = bmex (abv q 36 1975) (abv q 36 1973) (abv q 18 988) 5 :=
    affine_rec_loose q 36 1976 (by decide)
  have h33 : (abv q 72 3938) = bmex (abv q 72 3937) (abv q 72 3935) (abv q 36 1969) 5 :=
    affine_rec_loose q 72 3938 (by decide)
  have h34 : (abv q 72 3939) = bmex (abv q 72 3938) (abv q 72 3936) 5 (abv q 24 1313) :=
    affine_rec_loose q 72 3939 (by decide)
  have h35 : (abv q 72 3942) = bmex (abv q 72 3941) (abv q 72 3939) (abv q 36 1971) (abv q 24 1314) :=
    affine_rec_loose q 72 3942 (by decide)
  have h36 : (abv q 72 3944) = bmex (abv q 72 3943) (abv q 72 3941) (abv q 36 1972) 5 :=
    affine_rec_loose q 72 3944 (by decide)
  have h37 : (abv q 72 3945) = bmex (abv q 72 3944) (abv q 72 3942) 5 (abv q 24 1315) :=
    affine_rec_loose q 72 3945 (by decide)
  have h38 : (abv q 72 3948) = bmex (abv q 72 3947) (abv q 72 3945) (abv q 36 1974) (abv q 24 1316) :=
    affine_rec_loose q 72 3948 (by decide)
  have h39 : (abv q 72 3950) = bmex (abv q 72 3949) (abv q 72 3947) (abv q 36 1975) 5 :=
    affine_rec_loose q 72 3950 (by decide)
  have h40 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1967) 5 :=
    guess_bv_rec q 72 3924 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h41 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3924 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h42 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1968) (abv q 24 1312) :=
    guess_bv_rec q 72 3924 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h43 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 72 3924 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h44 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1969) 5 :=
    guess_bv_rec q 72 3924 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h45 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1313) :=
    guess_bv_rec q 72 3924 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h46 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1970) 5 :=
    guess_bv_rec q 72 3924 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3924 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1971) (abv q 24 1314) :=
    guess_bv_rec q 72 3924 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3924 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1972) 5 :=
    guess_bv_rec q 72 3924 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1315) :=
    guess_bv_rec q 72 3924 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1973) 5 :=
    guess_bv_rec q 72 3924 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3924 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1974) (abv q 24 1316) :=
    guess_bv_rec q 72 3924 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3924 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1964) 5 :=
    guess_bv_rec q 72 3924 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3924 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1965) (abv q 24 1310) :=
    guess_bv_rec q 72 3924 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 72 3924 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1966) 5 :=
    guess_bv_rec q 72 3924 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_6
    (abv q 12 654) (abv q 12 655) (abv q 12 656) (abv q 12 657) (abv q 12 658)
    (abv q 18 985) (abv q 18 986) (abv q 18 987) (abv q 18 988) (abv q 24 1307)
    (abv q 24 1309) (abv q 24 1310) (abv q 24 1311) (abv q 24 1312) (abv q 24 1313)
    (abv q 24 1314) (abv q 24 1315) (abv q 24 1316) (abv q 36 1964) (abv q 36 1965)
    (abv q 36 1966) (abv q 36 1967) (abv q 36 1968) (abv q 36 1969) (abv q 36 1970)
    (abv q 36 1971) (abv q 36 1972) (abv q 36 1973) (abv q 36 1974) (abv q 36 1975)
    (abv q 36 1976) (abv q 4 219) (abv q 6 329) (abv q 72 3935) (abv q 72 3936)
    (abv q 72 3937) (abv q 72 3938) (abv q 72 3939) (abv q 72 3941) (abv q 72 3942)
    (abv q 72 3943) (abv q 72 3944) (abv q 72 3945) (abv q 72 3947) (abv q 72 3948)
    (abv q 72 3949) (abv q 72 3950) (abv q 8 438) (gbv k a b 10) (gbv k a b 11)
    (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15) (gbv k a b 16)
    (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1) (gbv k a b 20)
    (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24) (gbv k a b 25)
    (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5) (gbv k a b 6)
    (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60
  have out23 := decode q 72 3947 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3948 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3949 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_6_2 (f9_979_2 f9_980_2 g12_1297_0 g12_1301_0 g12_1303_0 g12_1304_0 g12_1305_0 g12_1306_0 g12_1307_0 g12_1308_0 g12_1309_0 g18_1949_0 g18_1950_0 g18_1951_0 g18_1952_0 g18_1953_0 g18_1954_0 g18_1955_0 g18_1956_0 g18_1957_0 g18_1958_0 g18_1959_0 g18_1960_0 g18_1961_0 g18_1962_0 g18_1963_0 g36_3909_0 g36_3911_0 g36_3912_0 g36_3913_0 g36_3914_0 g36_3915_0 g36_3917_0 g36_3918_0 g36_3919_0 g36_3920_0 g36_3921_0 g36_3923_0 g36_3924_0 g36_3925_0 g36_3926_0 g6_651_0 g6_652_0 g6_653_0 g9_976_0 g9_977_0 g9_978_0 g9_979_0 g9_980_0 h6_10_0 h6_11_0 h6_12_0 h6_13_0 h6_14_0 h6_15_0 h6_16_0 h6_17_0 h6_18_0 h6_19_0 h6_1_0 h6_20_0 h6_21_0 h6_22_0 h6_23_0 h6_24_0 h6_25_0 h6_2_0 h6_3_0 h6_4_0 h6_5_0 h6_7_0 h6_8_0 h6_9_0 : BitVec 3)
    (h0 : g12_1297_0 = 0)
    (h1 : g12_1301_0 = 0)
    (h2 : g12_1303_0 = 0)
    (h3 : g12_1304_0 = 1 ∨ g12_1304_0 = 2)
    (h4 : g12_1307_0 = 0)
    (h5 : g12_1309_0 = 0)
    (h6 : g18_1949_0 = 0)
    (h7 : g18_1951_0 = 0)
    (h8 : g18_1955_0 = 0)
    (h9 : g18_1957_0 = 0)
    (h10 : g18_1958_0 = 1 ∨ g18_1958_0 = 2)
    (h11 : g18_1959_0 = 1 ∨ g18_1959_0 = 2 ∨ g18_1959_0 = 3)
    (h12 : g18_1961_0 = 0)
    (h13 : g18_1963_0 = 0)
    (h14 : g36_3911_0 = 0)
    (h15 : g36_3912_0 = 1 ∨ g36_3912_0 = 2 ∨ g36_3912_0 = 3 ∨ g36_3912_0 = 4)
    (h16 : g36_3913_0 = 0)
    (h17 : g36_3917_0 = 0)
    (h18 : g36_3919_0 = 0)
    (h19 : g36_3920_0 = 1 ∨ g36_3920_0 = 2)
    (h20 : g36_3923_0 = 0)
    (h21 : g36_3925_0 = 0)
    (h22 : g6_653_0 = 0)
    (h23 : h6_1_0 = 0)
    (h24 : h6_2_0 = 1 ∨ h6_2_0 = 2 ∨ h6_2_0 = 3)
    (h25 : g12_1304_0 = bmex g12_1303_0 g12_1301_0 g6_652_0 5)
    (h26 : g12_1306_0 = bmex g12_1305_0 g12_1303_0 g6_653_0 5)
    (h27 : g18_1952_0 = bmex g18_1951_0 g18_1949_0 g9_976_0 5)
    (h28 : g18_1953_0 = bmex g18_1952_0 g18_1950_0 5 g6_651_0)
    (h29 : g18_1956_0 = bmex g18_1955_0 g18_1953_0 g9_978_0 g6_652_0)
    (h30 : g18_1958_0 = bmex g18_1957_0 g18_1955_0 g9_979_0 5)
    (h31 : g18_1959_0 = bmex g18_1958_0 g18_1956_0 5 g6_653_0)
    (h32 : g18_1960_0 = bmex g18_1959_0 g18_1957_0 g9_980_0 5)
    (h33 : g36_3912_0 = bmex g36_3911_0 g36_3909_0 g18_1956_0 g12_1304_0)
    (h34 : g36_3914_0 = bmex g36_3913_0 g36_3911_0 g18_1957_0 5)
    (h35 : g36_3915_0 = bmex g36_3914_0 g36_3912_0 5 g12_1305_0)
    (h36 : g36_3918_0 = bmex g36_3917_0 g36_3915_0 g18_1959_0 g12_1306_0)
    (h37 : g36_3920_0 = bmex g36_3919_0 g36_3917_0 g18_1960_0 5)
    (h38 : g36_3921_0 = bmex g36_3920_0 g36_3918_0 5 g12_1307_0)
    (h39 : g36_3924_0 = bmex g36_3923_0 g36_3921_0 g18_1962_0 g12_1308_0)
    (h40 : g36_3926_0 = bmex g36_3925_0 g36_3923_0 g18_1963_0 5)
    (h41 : g9_979_0 = bmex g9_978_0 g9_976_0 f9_979_2 5)
    (h42 : g9_980_0 = bmex g9_979_0 g9_977_0 f9_980_2 5)
    (h43 : h6_10_0 = bmex h6_9_0 h6_7_0 g18_1955_0 5)
    (h44 : h6_11_0 = bmex h6_10_0 h6_8_0 5 5)
    (h45 : h6_12_0 = bmex h6_11_0 h6_9_0 g18_1956_0 g12_1304_0)
    (h46 : h6_13_0 = bmex h6_12_0 h6_10_0 5 5)
    (h47 : h6_14_0 = bmex h6_13_0 h6_11_0 g18_1957_0 5)
    (h48 : h6_15_0 = bmex h6_14_0 h6_12_0 5 g12_1305_0)
    (h49 : h6_16_0 = bmex h6_15_0 h6_13_0 g18_1958_0 5)
    (h50 : h6_17_0 = bmex h6_16_0 h6_14_0 5 5)
    (h51 : h6_18_0 = bmex h6_17_0 h6_15_0 g18_1959_0 g12_1306_0)
    (h52 : h6_19_0 = bmex h6_18_0 h6_16_0 5 5)
    (h53 : h6_20_0 = bmex h6_19_0 h6_17_0 g18_1960_0 5)
    (h54 : h6_21_0 = bmex h6_20_0 h6_18_0 5 g12_1307_0)
    (h55 : h6_22_0 = bmex h6_21_0 h6_19_0 g18_1961_0 5)
    (h56 : h6_23_0 = bmex h6_22_0 h6_20_0 5 5)
    (h57 : h6_24_0 = bmex h6_23_0 h6_21_0 g18_1962_0 g12_1308_0)
    (h58 : h6_25_0 = bmex h6_24_0 h6_22_0 5 5)
    (h59 : h6_4_0 = bmex h6_3_0 h6_1_0 g18_1952_0 5)
    (h60 : h6_5_0 = bmex h6_4_0 h6_2_0 5 5)
    (h61 : h6_8_0 = bmex h6_7_0 h6_5_0 g18_1954_0 5)
    : h6_23_0 = g36_3923_0 ∧ h6_24_0 = g36_3924_0 ∧ h6_25_0 = g36_3925_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_6_2 (q k a b : Nat) (hk : k = 6*q+650)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 36*q+3900 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 36*q+3923 := by omega
  have hpos24 : 6*k+24 = 36*q+3924 := by omega
  have hpos25 : 6*k+25 = 36*q+3925 := by omega
  have h0 : (abv q 12 1297) = 0 :=
    affine_domain_union q 12 1297 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 1301) = 0 :=
    affine_domain_union q 12 1301 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 12 1303) = 0 :=
    affine_domain_union q 12 1303 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 12 1304) = 1 ∨ (abv q 12 1304) = 2 :=
    affine_domain_union q 12 1304 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h4 : (abv q 12 1307) = 0 :=
    affine_domain_union q 12 1307 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 12 1309) = 0 :=
    affine_domain_union q 12 1309 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 18 1949) = 0 :=
    affine_domain_union q 18 1949 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 18 1951) = 0 :=
    affine_domain_union q 18 1951 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 18 1955) = 0 :=
    affine_domain_union q 18 1955 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 18 1957) = 0 :=
    affine_domain_union q 18 1957 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 18 1958) = 1 ∨ (abv q 18 1958) = 2 :=
    affine_domain_union q 18 1958 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h11 : (abv q 18 1959) = 1 ∨ (abv q 18 1959) = 2 ∨ (abv q 18 1959) = 3 :=
    affine_domain_union q 18 1959 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h12 : (abv q 18 1961) = 0 :=
    affine_domain_union q 18 1961 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 18 1963) = 0 :=
    affine_domain_union q 18 1963 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 36 3911) = 0 :=
    affine_domain_union q 36 3911 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 36 3912) = 1 ∨ (abv q 36 3912) = 2 ∨ (abv q 36 3912) = 3 ∨ (abv q 36 3912) = 4 :=
    affine_domain_union q 36 3912 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h16 : (abv q 36 3913) = 0 :=
    affine_domain_union q 36 3913 (by decide) (fun x => x = 0) (by decide)
  have h17 : (abv q 36 3917) = 0 :=
    affine_domain_union q 36 3917 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 36 3919) = 0 :=
    affine_domain_union q 36 3919 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 36 3920) = 1 ∨ (abv q 36 3920) = 2 :=
    affine_domain_union q 36 3920 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h20 : (abv q 36 3923) = 0 :=
    affine_domain_union q 36 3923 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 36 3925) = 0 :=
    affine_domain_union q 36 3925 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 6 653) = 0 :=
    affine_domain_union q 6 653 (by decide) (fun x => x = 0) (by decide)
  have h23 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h24 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h25 : (abv q 12 1304) = bmex (abv q 12 1303) (abv q 12 1301) (abv q 6 652) 5 :=
    affine_rec_loose q 12 1304 (by decide)
  have h26 : (abv q 12 1306) = bmex (abv q 12 1305) (abv q 12 1303) (abv q 6 653) 5 :=
    affine_rec_loose q 12 1306 (by decide)
  have h27 : (abv q 18 1952) = bmex (abv q 18 1951) (abv q 18 1949) (abv q 9 976) 5 :=
    affine_rec_loose q 18 1952 (by decide)
  have h28 : (abv q 18 1953) = bmex (abv q 18 1952) (abv q 18 1950) 5 (abv q 6 651) :=
    affine_rec_loose q 18 1953 (by decide)
  have h29 : (abv q 18 1956) = bmex (abv q 18 1955) (abv q 18 1953) (abv q 9 978) (abv q 6 652) :=
    affine_rec_loose q 18 1956 (by decide)
  have h30 : (abv q 18 1958) = bmex (abv q 18 1957) (abv q 18 1955) (abv q 9 979) 5 :=
    affine_rec_loose q 18 1958 (by decide)
  have h31 : (abv q 18 1959) = bmex (abv q 18 1958) (abv q 18 1956) 5 (abv q 6 653) :=
    affine_rec_loose q 18 1959 (by decide)
  have h32 : (abv q 18 1960) = bmex (abv q 18 1959) (abv q 18 1957) (abv q 9 980) 5 :=
    affine_rec_loose q 18 1960 (by decide)
  have h33 : (abv q 36 3912) = bmex (abv q 36 3911) (abv q 36 3909) (abv q 18 1956) (abv q 12 1304) :=
    affine_rec_loose q 36 3912 (by decide)
  have h34 : (abv q 36 3914) = bmex (abv q 36 3913) (abv q 36 3911) (abv q 18 1957) 5 :=
    affine_rec_loose q 36 3914 (by decide)
  have h35 : (abv q 36 3915) = bmex (abv q 36 3914) (abv q 36 3912) 5 (abv q 12 1305) :=
    affine_rec_loose q 36 3915 (by decide)
  have h36 : (abv q 36 3918) = bmex (abv q 36 3917) (abv q 36 3915) (abv q 18 1959) (abv q 12 1306) :=
    affine_rec_loose q 36 3918 (by decide)
  have h37 : (abv q 36 3920) = bmex (abv q 36 3919) (abv q 36 3917) (abv q 18 1960) 5 :=
    affine_rec_loose q 36 3920 (by decide)
  have h38 : (abv q 36 3921) = bmex (abv q 36 3920) (abv q 36 3918) 5 (abv q 12 1307) :=
    affine_rec_loose q 36 3921 (by decide)
  have h39 : (abv q 36 3924) = bmex (abv q 36 3923) (abv q 36 3921) (abv q 18 1962) (abv q 12 1308) :=
    affine_rec_loose q 36 3924 (by decide)
  have h40 : (abv q 36 3926) = bmex (abv q 36 3925) (abv q 36 3923) (abv q 18 1963) 5 :=
    affine_rec_loose q 36 3926 (by decide)
  have h41 : (abv q 9 979) = bmex (abv q 9 978) (abv q 9 976) (affineDivGuess q 9 979 2) 5 :=
    affine_rec_loose q 9 979 (by decide)
  have h42 : (abv q 9 980) = bmex (abv q 9 979) (abv q 9 977) (affineDivGuess q 9 980 2) 5 :=
    affine_rec_loose q 9 980 (by decide)
  have h43 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 18 1955) 5 :=
    guess_bv_rec q 36 3900 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h44 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 36 3900 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h45 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 18 1956) (abv q 12 1304) :=
    guess_bv_rec q 36 3900 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h46 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 36 3900 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 18 1957) 5 :=
    guess_bv_rec q 36 3900 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 12 1305) :=
    guess_bv_rec q 36 3900 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 18 1958) 5 :=
    guess_bv_rec q 36 3900 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 36 3900 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 18 1959) (abv q 12 1306) :=
    guess_bv_rec q 36 3900 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 36 3900 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 18 1960) 5 :=
    guess_bv_rec q 36 3900 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 12 1307) :=
    guess_bv_rec q 36 3900 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 18 1961) 5 :=
    guess_bv_rec q 36 3900 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 36 3900 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 18 1962) (abv q 12 1308) :=
    guess_bv_rec q 36 3900 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 36 3900 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 18 1952) 5 :=
    guess_bv_rec q 36 3900 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 36 3900 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 18 1954) 5 :=
    guess_bv_rec q 36 3900 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_6_2
    (affineDivGuess q 9 979 2) (affineDivGuess q 9 980 2) (abv q 12 1297) (abv q 12 1301) (abv q 12 1303)
    (abv q 12 1304) (abv q 12 1305) (abv q 12 1306) (abv q 12 1307) (abv q 12 1308)
    (abv q 12 1309) (abv q 18 1949) (abv q 18 1950) (abv q 18 1951) (abv q 18 1952)
    (abv q 18 1953) (abv q 18 1954) (abv q 18 1955) (abv q 18 1956) (abv q 18 1957)
    (abv q 18 1958) (abv q 18 1959) (abv q 18 1960) (abv q 18 1961) (abv q 18 1962)
    (abv q 18 1963) (abv q 36 3909) (abv q 36 3911) (abv q 36 3912) (abv q 36 3913)
    (abv q 36 3914) (abv q 36 3915) (abv q 36 3917) (abv q 36 3918) (abv q 36 3919)
    (abv q 36 3920) (abv q 36 3921) (abv q 36 3923) (abv q 36 3924) (abv q 36 3925)
    (abv q 36 3926) (abv q 6 651) (abv q 6 652) (abv q 6 653) (abv q 9 976)
    (abv q 9 977) (abv q 9 978) (abv q 9 979) (abv q 9 980) (gbv k a b 10)
    (gbv k a b 11) (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15)
    (gbv k a b 16) (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1)
    (gbv k a b 20) (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24)
    (gbv k a b 25) (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5)
    (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61
  have out23 := decode q 36 3923 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 36 3924 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 36 3925 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

end IMark
