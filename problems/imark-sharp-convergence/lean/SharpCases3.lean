import SharpCases2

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
private theorem circuit_36_17 (g108_1997_0 g108_1998_0 g108_1999_0 g108_2000_0 g108_2001_0 g108_2002_0 g108_2003_0 g108_2004_0 g108_2005_0 g108_2006_0 g108_2007_0 g108_2009_0 g12_223_0 g216_4007_0 g216_4008_0 g216_4009_0 g216_4010_0 g216_4011_0 g216_4013_0 g216_4014_0 g216_4015_0 g216_4016_0 g216_4017_0 g216_4018_0 g24_443_0 g24_445_0 g24_446_0 g36_667_0 g36_669_0 g54_1003_0 g72_1331_0 g72_1332_0 g72_1333_0 g72_1334_0 g72_1335_0 g72_1336_0 g72_1337_0 g72_1338_0 g72_1339_0 h36_10_0 h36_11_0 h36_12_0 h36_13_0 h36_14_0 h36_15_0 h36_16_0 h36_17_0 h36_18_0 h36_19_0 h36_1_0 h36_20_0 h36_21_0 h36_22_0 h36_23_0 h36_24_0 h36_25_0 h36_2_0 h36_3_0 h36_4_0 h36_5_0 h36_6_0 h36_7_0 h36_8_0 h36_9_0 : BitVec 3)
    (h0 : g108_1997_0 = 0)
    (h1 : g108_1999_0 = 0)
    (h2 : g108_2003_0 = 0)
    (h3 : g108_2004_0 = 1 ∨ g108_2004_0 = 2 ∨ g108_2004_0 = 3 ∨ g108_2004_0 = 4)
    (h4 : g108_2005_0 = 0)
    (h5 : g108_2007_0 = 0 ∨ g108_2007_0 = 1 ∨ g108_2007_0 = 2 ∨ g108_2007_0 = 3)
    (h6 : g108_2009_0 = 0)
    (h7 : g12_223_0 = 0)
    (h8 : g216_4007_0 = 0)
    (h9 : g216_4009_0 = 0)
    (h10 : g216_4013_0 = 0)
    (h11 : g216_4015_0 = 0)
    (h12 : g216_4017_0 = 1 ∨ g216_4017_0 = 2 ∨ g216_4017_0 = 3)
    (h13 : g24_443_0 = 0)
    (h14 : g24_445_0 = 0)
    (h15 : g36_667_0 = 0)
    (h16 : g36_669_0 = 1 ∨ g36_669_0 = 2 ∨ g36_669_0 = 3)
    (h17 : g54_1003_0 = 0)
    (h18 : g72_1331_0 = 0)
    (h19 : g72_1333_0 = 0)
    (h20 : g72_1335_0 = 1 ∨ g72_1335_0 = 2 ∨ g72_1335_0 = 3)
    (h21 : g72_1336_0 = 1 ∨ g72_1336_0 = 2 ∨ g72_1336_0 = 3)
    (h22 : g72_1337_0 = 0)
    (h23 : g72_1339_0 = 0)
    (h24 : h36_1_0 = 0)
    (h25 : h36_2_0 = 1 ∨ h36_2_0 = 2 ∨ h36_2_0 = 3)
    (h26 : g108_2006_0 = bmex g108_2005_0 g108_2003_0 g54_1003_0 5)
    (h27 : g108_2007_0 = bmex g108_2006_0 g108_2004_0 5 g36_669_0)
    (h28 : g216_4010_0 = bmex g216_4009_0 g216_4007_0 g108_2005_0 5)
    (h29 : g216_4011_0 = bmex g216_4010_0 g216_4008_0 5 g72_1337_0)
    (h30 : g216_4014_0 = bmex g216_4013_0 g216_4011_0 g108_2007_0 g72_1338_0)
    (h31 : g216_4017_0 = bmex g216_4016_0 g216_4014_0 5 g72_1339_0)
    (h32 : g216_4018_0 = bmex g216_4017_0 g216_4015_0 g108_2009_0 5)
    (h33 : g24_446_0 = bmex g24_445_0 g24_443_0 g12_223_0 5)
    (h34 : g72_1334_0 = bmex g72_1333_0 g72_1331_0 g36_667_0 5)
    (h35 : g72_1335_0 = bmex g72_1334_0 g72_1332_0 5 g24_445_0)
    (h36 : g72_1338_0 = bmex g72_1337_0 g72_1335_0 g36_669_0 g24_446_0)
    (h37 : h36_10_0 = bmex h36_9_0 h36_7_0 g108_2000_0 5)
    (h38 : h36_11_0 = bmex h36_10_0 h36_8_0 5 5)
    (h39 : h36_12_0 = bmex h36_11_0 h36_9_0 g108_2001_0 g72_1334_0)
    (h40 : h36_13_0 = bmex h36_12_0 h36_10_0 5 5)
    (h41 : h36_14_0 = bmex h36_13_0 h36_11_0 g108_2002_0 5)
    (h42 : h36_15_0 = bmex h36_14_0 h36_12_0 5 g72_1335_0)
    (h43 : h36_16_0 = bmex h36_15_0 h36_13_0 g108_2003_0 5)
    (h44 : h36_17_0 = bmex h36_16_0 h36_14_0 5 5)
    (h45 : h36_18_0 = bmex h36_17_0 h36_15_0 g108_2004_0 g72_1336_0)
    (h46 : h36_19_0 = bmex h36_18_0 h36_16_0 5 5)
    (h47 : h36_20_0 = bmex h36_19_0 h36_17_0 g108_2005_0 5)
    (h48 : h36_21_0 = bmex h36_20_0 h36_18_0 5 g72_1337_0)
    (h49 : h36_22_0 = bmex h36_21_0 h36_19_0 g108_2006_0 5)
    (h50 : h36_23_0 = bmex h36_22_0 h36_20_0 5 5)
    (h51 : h36_24_0 = bmex h36_23_0 h36_21_0 g108_2007_0 g72_1338_0)
    (h52 : h36_25_0 = bmex h36_24_0 h36_22_0 5 5)
    (h53 : h36_4_0 = bmex h36_3_0 h36_1_0 g108_1997_0 5)
    (h54 : h36_5_0 = bmex h36_4_0 h36_2_0 5 5)
    (h55 : h36_6_0 = bmex h36_5_0 h36_3_0 g108_1998_0 g72_1332_0)
    (h56 : h36_7_0 = bmex h36_6_0 h36_4_0 5 5)
    (h57 : h36_8_0 = bmex h36_7_0 h36_5_0 g108_1999_0 5)
    : h36_23_0 = g216_4013_0 ∧ h36_24_0 = g216_4014_0 ∧ h36_25_0 = g216_4015_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_36_17 (q k a b : Nat) (hk : k = 36*q+665)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 216*q+3990 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 216*q+4013 := by omega
  have hpos24 : 6*k+24 = 216*q+4014 := by omega
  have hpos25 : 6*k+25 = 216*q+4015 := by omega
  have h0 : (abv q 108 1997) = 0 :=
    affine_domain_union q 108 1997 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 108 1999) = 0 :=
    affine_domain_union q 108 1999 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 108 2003) = 0 :=
    affine_domain_union q 108 2003 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 108 2004) = 1 ∨ (abv q 108 2004) = 2 ∨ (abv q 108 2004) = 3 ∨ (abv q 108 2004) = 4 :=
    affine_domain_union q 108 2004 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h4 : (abv q 108 2005) = 0 :=
    affine_domain_union q 108 2005 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 108 2007) = 0 ∨ (abv q 108 2007) = 1 ∨ (abv q 108 2007) = 2 ∨ (abv q 108 2007) = 3 :=
    affine_domain_union q 108 2007 (by decide) (fun x => x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h6 : (abv q 108 2009) = 0 :=
    affine_domain_union q 108 2009 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 12 223) = 0 :=
    affine_domain_union q 12 223 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 216 4007) = 0 :=
    affine_domain_union q 216 4007 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 216 4009) = 0 :=
    affine_domain_union q 216 4009 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 216 4013) = 0 :=
    affine_domain_union q 216 4013 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 216 4015) = 0 :=
    affine_domain_union q 216 4015 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 216 4017) = 1 ∨ (abv q 216 4017) = 2 ∨ (abv q 216 4017) = 3 :=
    affine_domain_union q 216 4017 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h13 : (abv q 24 443) = 0 :=
    affine_domain_union q 24 443 (by decide) (fun x => x = 0) (by decide)
  have h14 : (abv q 24 445) = 0 :=
    affine_domain_union q 24 445 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 36 667) = 0 :=
    affine_domain_union q 36 667 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 669) = 1 ∨ (abv q 36 669) = 2 ∨ (abv q 36 669) = 3 :=
    affine_domain_union q 36 669 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h17 : (abv q 54 1003) = 0 :=
    affine_domain_union q 54 1003 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 72 1331) = 0 :=
    affine_domain_union q 72 1331 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 72 1333) = 0 :=
    affine_domain_union q 72 1333 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 72 1335) = 1 ∨ (abv q 72 1335) = 2 ∨ (abv q 72 1335) = 3 :=
    affine_domain_union q 72 1335 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h21 : (abv q 72 1336) = 1 ∨ (abv q 72 1336) = 2 ∨ (abv q 72 1336) = 3 :=
    affine_domain_union q 72 1336 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h22 : (abv q 72 1337) = 0 :=
    affine_domain_union q 72 1337 (by decide) (fun x => x = 0) (by decide)
  have h23 : (abv q 72 1339) = 0 :=
    affine_domain_union q 72 1339 (by decide) (fun x => x = 0) (by decide)
  have h24 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h25 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h26 : (abv q 108 2006) = bmex (abv q 108 2005) (abv q 108 2003) (abv q 54 1003) 5 :=
    affine_rec_loose q 108 2006 (by decide)
  have h27 : (abv q 108 2007) = bmex (abv q 108 2006) (abv q 108 2004) 5 (abv q 36 669) :=
    affine_rec_loose q 108 2007 (by decide)
  have h28 : (abv q 216 4010) = bmex (abv q 216 4009) (abv q 216 4007) (abv q 108 2005) 5 :=
    affine_rec_loose q 216 4010 (by decide)
  have h29 : (abv q 216 4011) = bmex (abv q 216 4010) (abv q 216 4008) 5 (abv q 72 1337) :=
    affine_rec_loose q 216 4011 (by decide)
  have h30 : (abv q 216 4014) = bmex (abv q 216 4013) (abv q 216 4011) (abv q 108 2007) (abv q 72 1338) :=
    affine_rec_loose q 216 4014 (by decide)
  have h31 : (abv q 216 4017) = bmex (abv q 216 4016) (abv q 216 4014) 5 (abv q 72 1339) :=
    affine_rec_loose q 216 4017 (by decide)
  have h32 : (abv q 216 4018) = bmex (abv q 216 4017) (abv q 216 4015) (abv q 108 2009) 5 :=
    affine_rec_loose q 216 4018 (by decide)
  have h33 : (abv q 24 446) = bmex (abv q 24 445) (abv q 24 443) (abv q 12 223) 5 :=
    affine_rec_loose q 24 446 (by decide)
  have h34 : (abv q 72 1334) = bmex (abv q 72 1333) (abv q 72 1331) (abv q 36 667) 5 :=
    affine_rec_loose q 72 1334 (by decide)
  have h35 : (abv q 72 1335) = bmex (abv q 72 1334) (abv q 72 1332) 5 (abv q 24 445) :=
    affine_rec_loose q 72 1335 (by decide)
  have h36 : (abv q 72 1338) = bmex (abv q 72 1337) (abv q 72 1335) (abv q 36 669) (abv q 24 446) :=
    affine_rec_loose q 72 1338 (by decide)
  have h37 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 108 2000) 5 :=
    guess_bv_rec q 216 3990 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h38 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 216 3990 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h39 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 108 2001) (abv q 72 1334) :=
    guess_bv_rec q 216 3990 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h40 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 216 3990 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h41 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 108 2002) 5 :=
    guess_bv_rec q 216 3990 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h42 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 72 1335) :=
    guess_bv_rec q 216 3990 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h43 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 108 2003) 5 :=
    guess_bv_rec q 216 3990 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h44 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 216 3990 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h45 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 108 2004) (abv q 72 1336) :=
    guess_bv_rec q 216 3990 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h46 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 216 3990 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 108 2005) 5 :=
    guess_bv_rec q 216 3990 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 72 1337) :=
    guess_bv_rec q 216 3990 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 108 2006) 5 :=
    guess_bv_rec q 216 3990 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 216 3990 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 108 2007) (abv q 72 1338) :=
    guess_bv_rec q 216 3990 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 216 3990 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 108 1997) 5 :=
    guess_bv_rec q 216 3990 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 216 3990 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 108 1998) (abv q 72 1332) :=
    guess_bv_rec q 216 3990 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 216 3990 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 108 1999) 5 :=
    guess_bv_rec q 216 3990 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_36_17
    (abv q 108 1997) (abv q 108 1998) (abv q 108 1999) (abv q 108 2000) (abv q 108 2001)
    (abv q 108 2002) (abv q 108 2003) (abv q 108 2004) (abv q 108 2005) (abv q 108 2006)
    (abv q 108 2007) (abv q 108 2009) (abv q 12 223) (abv q 216 4007) (abv q 216 4008)
    (abv q 216 4009) (abv q 216 4010) (abv q 216 4011) (abv q 216 4013) (abv q 216 4014)
    (abv q 216 4015) (abv q 216 4016) (abv q 216 4017) (abv q 216 4018) (abv q 24 443)
    (abv q 24 445) (abv q 24 446) (abv q 36 667) (abv q 36 669) (abv q 54 1003)
    (abv q 72 1331) (abv q 72 1332) (abv q 72 1333) (abv q 72 1334) (abv q 72 1335)
    (abv q 72 1336) (abv q 72 1337) (abv q 72 1338) (abv q 72 1339) (gbv k a b 10)
    (gbv k a b 11) (gbv k a b 12) (gbv k a b 13) (gbv k a b 14) (gbv k a b 15)
    (gbv k a b 16) (gbv k a b 17) (gbv k a b 18) (gbv k a b 19) (gbv k a b 1)
    (gbv k a b 20) (gbv k a b 21) (gbv k a b 22) (gbv k a b 23) (gbv k a b 24)
    (gbv k a b 25) (gbv k a b 2) (gbv k a b 3) (gbv k a b 4) (gbv k a b 5)
    (gbv k a b 6) (gbv k a b 7) (gbv k a b 8) (gbv k a b 9)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57
  have out23 := decode q 216 4013 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 216 4014 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 216 4015 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_36_29 (g108_2033_0 g108_2034_0 g108_2035_0 g108_2036_0 g108_2037_0 g108_2038_0 g108_2039_0 g108_2040_0 g108_2041_0 g108_2042_0 g108_2043_0 g108_2045_0 g12_226_0 g12_227_0 g18_339_0 g216_4077_0 g216_4079_0 g216_4080_0 g216_4081_0 g216_4082_0 g216_4083_0 g216_4085_0 g216_4086_0 g216_4087_0 g24_449_0 g24_450_0 g24_451_0 g24_452_0 g24_453_0 g24_454_0 g36_675_0 g36_677_0 g36_678_0 g36_679_0 g36_680_0 g36_681_0 g54_1019_0 g54_1021_0 g72_1353_0 g72_1355_0 g72_1356_0 g72_1357_0 g72_1358_0 g72_1359_0 g72_1360_0 g72_1361_0 g72_1362_0 g8_151_0 h36_10_0 h36_11_0 h36_12_0 h36_13_0 h36_14_0 h36_15_0 h36_16_0 h36_17_0 h36_18_0 h36_19_0 h36_1_0 h36_20_0 h36_21_0 h36_22_0 h36_23_0 h36_24_0 h36_25_0 h36_2_0 h36_3_0 h36_4_0 h36_5_0 h36_6_0 h36_7_0 h36_8_0 h36_9_0 : BitVec 3)
    (h0 : g108_2033_0 = 0)
    (h1 : g108_2035_0 = 0)
    (h2 : g108_2039_0 = 0)
    (h3 : g108_2040_0 = 1 ∨ g108_2040_0 = 2 ∨ g108_2040_0 = 3 ∨ g108_2040_0 = 4)
    (h4 : g108_2041_0 = 0)
    (h5 : g108_2045_0 = 0)
    (h6 : g12_227_0 = 0)
    (h7 : g216_4079_0 = 0)
    (h8 : g216_4081_0 = 0)
    (h9 : g216_4085_0 = 0)
    (h10 : g216_4087_0 = 0)
    (h11 : g24_449_0 = 0)
    (h12 : g24_451_0 = 0)
    (h13 : g24_452_0 = 1 ∨ g24_452_0 = 2)
    (h14 : g36_677_0 = 0)
    (h15 : g36_679_0 = 0)
    (h16 : g36_681_0 = 1 ∨ g36_681_0 = 2 ∨ g36_681_0 = 3)
    (h17 : g54_1019_0 = 0)
    (h18 : g54_1021_0 = 0)
    (h19 : g72_1355_0 = 0)
    (h20 : g72_1356_0 = 1 ∨ g72_1356_0 = 2 ∨ g72_1356_0 = 3 ∨ g72_1356_0 = 4)
    (h21 : g72_1357_0 = 0)
    (h22 : g72_1360_0 = 1 ∨ g72_1360_0 = 2 ∨ g72_1360_0 = 3)
    (h23 : g72_1361_0 = 0)
    (h24 : h36_1_0 = 0)
    (h25 : h36_2_0 = 1 ∨ h36_2_0 = 2 ∨ h36_2_0 = 3)
    (h26 : g108_2037_0 = bmex g108_2036_0 g108_2034_0 5 g36_679_0)
    (h27 : g108_2038_0 = bmex g108_2037_0 g108_2035_0 g54_1019_0 5)
    (h28 : g108_2042_0 = bmex g108_2041_0 g108_2039_0 g54_1021_0 5)
    (h29 : g108_2043_0 = bmex g108_2042_0 g108_2040_0 5 g36_681_0)
    (h30 : g216_4080_0 = bmex g216_4079_0 g216_4077_0 g108_2040_0 g72_1360_0)
    (h31 : g216_4082_0 = bmex g216_4081_0 g216_4079_0 g108_2041_0 5)
    (h32 : g216_4083_0 = bmex g216_4082_0 g216_4080_0 5 g72_1361_0)
    (h33 : g216_4086_0 = bmex g216_4085_0 g216_4083_0 g108_2043_0 g72_1362_0)
    (h34 : g24_452_0 = bmex g24_451_0 g24_449_0 g12_226_0 5)
    (h35 : g24_453_0 = bmex g24_452_0 g24_450_0 5 g8_151_0)
    (h36 : g24_454_0 = bmex g24_453_0 g24_451_0 g12_227_0 5)
    (h37 : g36_678_0 = bmex g36_677_0 g36_675_0 g18_339_0 g12_226_0)
    (h38 : g36_681_0 = bmex g36_680_0 g36_678_0 5 g12_227_0)
    (h39 : g72_1356_0 = bmex g72_1355_0 g72_1353_0 g36_678_0 g24_452_0)
    (h40 : g72_1358_0 = bmex g72_1357_0 g72_1355_0 g36_679_0 5)
    (h41 : g72_1359_0 = bmex g72_1358_0 g72_1356_0 5 g24_453_0)
    (h42 : g72_1360_0 = bmex g72_1359_0 g72_1357_0 g36_680_0 5)
    (h43 : g72_1362_0 = bmex g72_1361_0 g72_1359_0 g36_681_0 g24_454_0)
    (h44 : h36_10_0 = bmex h36_9_0 h36_7_0 g108_2036_0 5)
    (h45 : h36_11_0 = bmex h36_10_0 h36_8_0 5 5)
    (h46 : h36_12_0 = bmex h36_11_0 h36_9_0 g108_2037_0 g72_1358_0)
    (h47 : h36_13_0 = bmex h36_12_0 h36_10_0 5 5)
    (h48 : h36_14_0 = bmex h36_13_0 h36_11_0 g108_2038_0 5)
    (h49 : h36_15_0 = bmex h36_14_0 h36_12_0 5 g72_1359_0)
    (h50 : h36_16_0 = bmex h36_15_0 h36_13_0 g108_2039_0 5)
    (h51 : h36_17_0 = bmex h36_16_0 h36_14_0 5 5)
    (h52 : h36_18_0 = bmex h36_17_0 h36_15_0 g108_2040_0 g72_1360_0)
    (h53 : h36_19_0 = bmex h36_18_0 h36_16_0 5 5)
    (h54 : h36_20_0 = bmex h36_19_0 h36_17_0 g108_2041_0 5)
    (h55 : h36_21_0 = bmex h36_20_0 h36_18_0 5 g72_1361_0)
    (h56 : h36_22_0 = bmex h36_21_0 h36_19_0 g108_2042_0 5)
    (h57 : h36_23_0 = bmex h36_22_0 h36_20_0 5 5)
    (h58 : h36_24_0 = bmex h36_23_0 h36_21_0 g108_2043_0 g72_1362_0)
    (h59 : h36_25_0 = bmex h36_24_0 h36_22_0 5 5)
    (h60 : h36_4_0 = bmex h36_3_0 h36_1_0 g108_2033_0 5)
    (h61 : h36_5_0 = bmex h36_4_0 h36_2_0 5 5)
    (h62 : h36_6_0 = bmex h36_5_0 h36_3_0 g108_2034_0 g72_1356_0)
    (h63 : h36_7_0 = bmex h36_6_0 h36_4_0 5 5)
    (h64 : h36_8_0 = bmex h36_7_0 h36_5_0 g108_2035_0 5)
    (h65 : h36_9_0 = bmex h36_8_0 h36_6_0 5 g72_1357_0)
    : h36_23_0 = g216_4085_0 ∧ h36_24_0 = g216_4086_0 ∧ h36_25_0 = g216_4087_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_36_29 (q k a b : Nat) (hk : k = 36*q+677)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 216*q+4062 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 216*q+4085 := by omega
  have hpos24 : 6*k+24 = 216*q+4086 := by omega
  have hpos25 : 6*k+25 = 216*q+4087 := by omega
  have h0 : (abv q 108 2033) = 0 :=
    affine_domain_union q 108 2033 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 108 2035) = 0 :=
    affine_domain_union q 108 2035 (by decide) (fun x => x = 0) (by decide)
  have h2 : (abv q 108 2039) = 0 :=
    affine_domain_union q 108 2039 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 108 2040) = 1 ∨ (abv q 108 2040) = 2 ∨ (abv q 108 2040) = 3 ∨ (abv q 108 2040) = 4 :=
    affine_domain_union q 108 2040 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h4 : (abv q 108 2041) = 0 :=
    affine_domain_union q 108 2041 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 108 2045) = 0 :=
    affine_domain_union q 108 2045 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 12 227) = 0 :=
    affine_domain_union q 12 227 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 216 4079) = 0 :=
    affine_domain_union q 216 4079 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 216 4081) = 0 :=
    affine_domain_union q 216 4081 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 216 4085) = 0 :=
    affine_domain_union q 216 4085 (by decide) (fun x => x = 0) (by decide)
  have h10 : (abv q 216 4087) = 0 :=
    affine_domain_union q 216 4087 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 24 449) = 0 :=
    affine_domain_union q 24 449 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 24 451) = 0 :=
    affine_domain_union q 24 451 (by decide) (fun x => x = 0) (by decide)
  have h13 : (abv q 24 452) = 1 ∨ (abv q 24 452) = 2 :=
    affine_domain_union q 24 452 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h14 : (abv q 36 677) = 0 :=
    affine_domain_union q 36 677 (by decide) (fun x => x = 0) (by decide)
  have h15 : (abv q 36 679) = 0 :=
    affine_domain_union q 36 679 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 681) = 1 ∨ (abv q 36 681) = 2 ∨ (abv q 36 681) = 3 :=
    affine_domain_union q 36 681 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h17 : (abv q 54 1019) = 0 :=
    affine_domain_union q 54 1019 (by decide) (fun x => x = 0) (by decide)
  have h18 : (abv q 54 1021) = 0 :=
    affine_domain_union q 54 1021 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 72 1355) = 0 :=
    affine_domain_union q 72 1355 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 72 1356) = 1 ∨ (abv q 72 1356) = 2 ∨ (abv q 72 1356) = 3 ∨ (abv q 72 1356) = 4 :=
    affine_domain_union q 72 1356 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h21 : (abv q 72 1357) = 0 :=
    affine_domain_union q 72 1357 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 1360) = 1 ∨ (abv q 72 1360) = 2 ∨ (abv q 72 1360) = 3 :=
    affine_domain_union q 72 1360 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h23 : (abv q 72 1361) = 0 :=
    affine_domain_union q 72 1361 (by decide) (fun x => x = 0) (by decide)
  have h24 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h25 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h26 : (abv q 108 2037) = bmex (abv q 108 2036) (abv q 108 2034) 5 (abv q 36 679) :=
    affine_rec_loose q 108 2037 (by decide)
  have h27 : (abv q 108 2038) = bmex (abv q 108 2037) (abv q 108 2035) (abv q 54 1019) 5 :=
    affine_rec_loose q 108 2038 (by decide)
  have h28 : (abv q 108 2042) = bmex (abv q 108 2041) (abv q 108 2039) (abv q 54 1021) 5 :=
    affine_rec_loose q 108 2042 (by decide)
  have h29 : (abv q 108 2043) = bmex (abv q 108 2042) (abv q 108 2040) 5 (abv q 36 681) :=
    affine_rec_loose q 108 2043 (by decide)
  have h30 : (abv q 216 4080) = bmex (abv q 216 4079) (abv q 216 4077) (abv q 108 2040) (abv q 72 1360) :=
    affine_rec_loose q 216 4080 (by decide)
  have h31 : (abv q 216 4082) = bmex (abv q 216 4081) (abv q 216 4079) (abv q 108 2041) 5 :=
    affine_rec_loose q 216 4082 (by decide)
  have h32 : (abv q 216 4083) = bmex (abv q 216 4082) (abv q 216 4080) 5 (abv q 72 1361) :=
    affine_rec_loose q 216 4083 (by decide)
  have h33 : (abv q 216 4086) = bmex (abv q 216 4085) (abv q 216 4083) (abv q 108 2043) (abv q 72 1362) :=
    affine_rec_loose q 216 4086 (by decide)
  have h34 : (abv q 24 452) = bmex (abv q 24 451) (abv q 24 449) (abv q 12 226) 5 :=
    affine_rec_loose q 24 452 (by decide)
  have h35 : (abv q 24 453) = bmex (abv q 24 452) (abv q 24 450) 5 (abv q 8 151) :=
    affine_rec_loose q 24 453 (by decide)
  have h36 : (abv q 24 454) = bmex (abv q 24 453) (abv q 24 451) (abv q 12 227) 5 :=
    affine_rec_loose q 24 454 (by decide)
  have h37 : (abv q 36 678) = bmex (abv q 36 677) (abv q 36 675) (abv q 18 339) (abv q 12 226) :=
    affine_rec_loose q 36 678 (by decide)
  have h38 : (abv q 36 681) = bmex (abv q 36 680) (abv q 36 678) 5 (abv q 12 227) :=
    affine_rec_loose q 36 681 (by decide)
  have h39 : (abv q 72 1356) = bmex (abv q 72 1355) (abv q 72 1353) (abv q 36 678) (abv q 24 452) :=
    affine_rec_loose q 72 1356 (by decide)
  have h40 : (abv q 72 1358) = bmex (abv q 72 1357) (abv q 72 1355) (abv q 36 679) 5 :=
    affine_rec_loose q 72 1358 (by decide)
  have h41 : (abv q 72 1359) = bmex (abv q 72 1358) (abv q 72 1356) 5 (abv q 24 453) :=
    affine_rec_loose q 72 1359 (by decide)
  have h42 : (abv q 72 1360) = bmex (abv q 72 1359) (abv q 72 1357) (abv q 36 680) 5 :=
    affine_rec_loose q 72 1360 (by decide)
  have h43 : (abv q 72 1362) = bmex (abv q 72 1361) (abv q 72 1359) (abv q 36 681) (abv q 24 454) :=
    affine_rec_loose q 72 1362 (by decide)
  have h44 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 108 2036) 5 :=
    guess_bv_rec q 216 4062 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h45 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 216 4062 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h46 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 108 2037) (abv q 72 1358) :=
    guess_bv_rec q 216 4062 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h47 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 216 4062 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h48 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 108 2038) 5 :=
    guess_bv_rec q 216 4062 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h49 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 72 1359) :=
    guess_bv_rec q 216 4062 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h50 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 108 2039) 5 :=
    guess_bv_rec q 216 4062 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h51 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 216 4062 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h52 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 108 2040) (abv q 72 1360) :=
    guess_bv_rec q 216 4062 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h53 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 216 4062 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h54 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 108 2041) 5 :=
    guess_bv_rec q 216 4062 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h55 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 72 1361) :=
    guess_bv_rec q 216 4062 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h56 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 108 2042) 5 :=
    guess_bv_rec q 216 4062 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h57 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 216 4062 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h58 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 108 2043) (abv q 72 1362) :=
    guess_bv_rec q 216 4062 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h59 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 216 4062 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h60 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 108 2033) 5 :=
    guess_bv_rec q 216 4062 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 216 4062 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 108 2034) (abv q 72 1356) :=
    guess_bv_rec q 216 4062 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 216 4062 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 108 2035) 5 :=
    guess_bv_rec q 216 4062 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 72 1357) :=
    guess_bv_rec q 216 4062 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_36_29
    (abv q 108 2033) (abv q 108 2034) (abv q 108 2035) (abv q 108 2036) (abv q 108 2037)
    (abv q 108 2038) (abv q 108 2039) (abv q 108 2040) (abv q 108 2041) (abv q 108 2042)
    (abv q 108 2043) (abv q 108 2045) (abv q 12 226) (abv q 12 227) (abv q 18 339)
    (abv q 216 4077) (abv q 216 4079) (abv q 216 4080) (abv q 216 4081) (abv q 216 4082)
    (abv q 216 4083) (abv q 216 4085) (abv q 216 4086) (abv q 216 4087) (abv q 24 449)
    (abv q 24 450) (abv q 24 451) (abv q 24 452) (abv q 24 453) (abv q 24 454)
    (abv q 36 675) (abv q 36 677) (abv q 36 678) (abv q 36 679) (abv q 36 680)
    (abv q 36 681) (abv q 54 1019) (abv q 54 1021) (abv q 72 1353) (abv q 72 1355)
    (abv q 72 1356) (abv q 72 1357) (abv q 72 1358) (abv q 72 1359) (abv q 72 1360)
    (abv q 72 1361) (abv q 72 1362) (abv q 8 151) (gbv k a b 10) (gbv k a b 11)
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
  have out23 := decode q 216 4085 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 216 4086 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 216 4087 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

private theorem circuit_12_9 (g12_654_0 g12_655_0 g12_656_0 g12_657_0 g12_658_0 g12_659_0 g12_660_0 g12_661_0 g18_985_0 g18_987_0 g18_988_0 g18_989_0 g18_990_0 g18_991_0 g24_1313_0 g24_1314_0 g24_1315_0 g24_1316_0 g24_1317_0 g24_1318_0 g24_1319_0 g24_1320_0 g24_1321_0 g24_1322_0 g36_1968_0 g36_1970_0 g36_1971_0 g36_1973_0 g36_1974_0 g36_1975_0 g36_1976_0 g36_1977_0 g36_1978_0 g36_1979_0 g36_1980_0 g36_1981_0 g36_1982_0 g36_1983_0 g36_1985_0 g4_219_0 g6_329_0 g72_3945_0 g72_3947_0 g72_3948_0 g72_3949_0 g72_3950_0 g72_3951_0 g72_3953_0 g72_3954_0 g72_3955_0 g72_3956_0 g72_3957_0 g72_3959_0 g72_3960_0 g72_3961_0 g72_3962_0 g72_3963_0 g72_3965_0 g72_3966_0 g72_3967_0 g8_439_0 g8_440_0 g9_494_0 h12_10_0 h12_11_0 h12_12_0 h12_13_0 h12_14_0 h12_15_0 h12_16_0 h12_17_0 h12_18_0 h12_19_0 h12_1_0 h12_20_0 h12_21_0 h12_22_0 h12_23_0 h12_24_0 h12_25_0 h12_2_0 h12_3_0 h12_4_0 h12_5_0 h12_6_0 h12_7_0 h12_8_0 h12_9_0 : BitVec 3)
    (h0 : g12_655_0 = 0)
    (h1 : g12_658_0 = 1 ∨ g12_658_0 = 2 ∨ g12_658_0 = 3)
    (h2 : g12_659_0 = 0)
    (h3 : g12_661_0 = 0)
    (h4 : g18_985_0 = 0)
    (h5 : g18_989_0 = 0)
    (h6 : g18_991_0 = 0)
    (h7 : g24_1313_0 = 0)
    (h8 : g24_1315_0 = 0)
    (h9 : g24_1316_0 = 1 ∨ g24_1316_0 = 2)
    (h10 : g24_1319_0 = 0)
    (h11 : g24_1321_0 = 0)
    (h12 : g36_1968_0 = 1 ∨ g36_1968_0 = 2 ∨ g36_1968_0 = 3 ∨ g36_1968_0 = 4)
    (h13 : g36_1970_0 = 1 ∨ g36_1970_0 = 2)
    (h14 : g36_1971_0 = 0 ∨ g36_1971_0 = 1 ∨ g36_1971_0 = 2 ∨ g36_1971_0 = 3)
    (h15 : g36_1973_0 = 0)
    (h16 : g36_1975_0 = 0)
    (h17 : g36_1976_0 = 1 ∨ g36_1976_0 = 2)
    (h18 : g36_1979_0 = 0)
    (h19 : g36_1981_0 = 0)
    (h20 : g36_1985_0 = 0)
    (h21 : g6_329_0 = 0)
    (h22 : g72_3947_0 = 0)
    (h23 : g72_3948_0 = 1 ∨ g72_3948_0 = 2 ∨ g72_3948_0 = 3 ∨ g72_3948_0 = 4)
    (h24 : g72_3949_0 = 0)
    (h25 : g72_3953_0 = 0)
    (h26 : g72_3955_0 = 0)
    (h27 : g72_3956_0 = 1 ∨ g72_3956_0 = 2)
    (h28 : g72_3959_0 = 0)
    (h29 : g72_3961_0 = 0)
    (h30 : g72_3965_0 = 0)
    (h31 : g72_3967_0 = 0)
    (h32 : h12_1_0 = 0)
    (h33 : h12_2_0 = 1 ∨ h12_2_0 = 2 ∨ h12_2_0 = 3)
    (h34 : g12_657_0 = bmex g12_656_0 g12_654_0 5 g4_219_0)
    (h35 : g12_658_0 = bmex g12_657_0 g12_655_0 g6_329_0 5)
    (h36 : g18_988_0 = bmex g18_987_0 g18_985_0 g9_494_0 5)
    (h37 : g24_1316_0 = bmex g24_1315_0 g24_1313_0 g12_658_0 5)
    (h38 : g24_1317_0 = bmex g24_1316_0 g24_1314_0 5 g8_439_0)
    (h39 : g24_1318_0 = bmex g24_1317_0 g24_1315_0 g12_659_0 5)
    (h40 : g24_1320_0 = bmex g24_1319_0 g24_1317_0 g12_660_0 g8_440_0)
    (h41 : g24_1322_0 = bmex g24_1321_0 g24_1319_0 g12_661_0 5)
    (h42 : g36_1971_0 = bmex g36_1970_0 g36_1968_0 5 g12_657_0)
    (h43 : g36_1974_0 = bmex g36_1973_0 g36_1971_0 g18_987_0 g12_658_0)
    (h44 : g36_1976_0 = bmex g36_1975_0 g36_1973_0 g18_988_0 5)
    (h45 : g36_1977_0 = bmex g36_1976_0 g36_1974_0 5 g12_659_0)
    (h46 : g36_1978_0 = bmex g36_1977_0 g36_1975_0 g18_989_0 5)
    (h47 : g36_1980_0 = bmex g36_1979_0 g36_1977_0 g18_990_0 g12_660_0)
    (h48 : g36_1982_0 = bmex g36_1981_0 g36_1979_0 g18_991_0 5)
    (h49 : g36_1983_0 = bmex g36_1982_0 g36_1980_0 5 g12_661_0)
    (h50 : g72_3948_0 = bmex g72_3947_0 g72_3945_0 g36_1974_0 g24_1316_0)
    (h51 : g72_3950_0 = bmex g72_3949_0 g72_3947_0 g36_1975_0 5)
    (h52 : g72_3951_0 = bmex g72_3950_0 g72_3948_0 5 g24_1317_0)
    (h53 : g72_3954_0 = bmex g72_3953_0 g72_3951_0 g36_1977_0 g24_1318_0)
    (h54 : g72_3956_0 = bmex g72_3955_0 g72_3953_0 g36_1978_0 5)
    (h55 : g72_3957_0 = bmex g72_3956_0 g72_3954_0 5 g24_1319_0)
    (h56 : g72_3960_0 = bmex g72_3959_0 g72_3957_0 g36_1980_0 g24_1320_0)
    (h57 : g72_3962_0 = bmex g72_3961_0 g72_3959_0 g36_1981_0 5)
    (h58 : g72_3963_0 = bmex g72_3962_0 g72_3960_0 5 g24_1321_0)
    (h59 : g72_3966_0 = bmex g72_3965_0 g72_3963_0 g36_1983_0 g24_1322_0)
    (h60 : h12_10_0 = bmex h12_9_0 h12_7_0 g36_1976_0 5)
    (h61 : h12_11_0 = bmex h12_10_0 h12_8_0 5 5)
    (h62 : h12_12_0 = bmex h12_11_0 h12_9_0 g36_1977_0 g24_1318_0)
    (h63 : h12_13_0 = bmex h12_12_0 h12_10_0 5 5)
    (h64 : h12_14_0 = bmex h12_13_0 h12_11_0 g36_1978_0 5)
    (h65 : h12_15_0 = bmex h12_14_0 h12_12_0 5 g24_1319_0)
    (h66 : h12_16_0 = bmex h12_15_0 h12_13_0 g36_1979_0 5)
    (h67 : h12_17_0 = bmex h12_16_0 h12_14_0 5 5)
    (h68 : h12_18_0 = bmex h12_17_0 h12_15_0 g36_1980_0 g24_1320_0)
    (h69 : h12_19_0 = bmex h12_18_0 h12_16_0 5 5)
    (h70 : h12_20_0 = bmex h12_19_0 h12_17_0 g36_1981_0 5)
    (h71 : h12_21_0 = bmex h12_20_0 h12_18_0 5 g24_1321_0)
    (h72 : h12_22_0 = bmex h12_21_0 h12_19_0 g36_1982_0 5)
    (h73 : h12_23_0 = bmex h12_22_0 h12_20_0 5 5)
    (h74 : h12_24_0 = bmex h12_23_0 h12_21_0 g36_1983_0 g24_1322_0)
    (h75 : h12_25_0 = bmex h12_24_0 h12_22_0 5 5)
    (h76 : h12_4_0 = bmex h12_3_0 h12_1_0 g36_1973_0 5)
    (h77 : h12_5_0 = bmex h12_4_0 h12_2_0 5 5)
    (h78 : h12_6_0 = bmex h12_5_0 h12_3_0 g36_1974_0 g24_1316_0)
    (h79 : h12_7_0 = bmex h12_6_0 h12_4_0 5 5)
    (h80 : h12_8_0 = bmex h12_7_0 h12_5_0 g36_1975_0 5)
    (h81 : h12_9_0 = bmex h12_8_0 h12_6_0 5 g24_1317_0)
    : h12_23_0 = g72_3965_0 ∧ h12_24_0 = g72_3966_0 ∧ h12_25_0 = g72_3967_0 := by
  simp only [bmex] at *
  bv_decide

theorem sharp_progression_12_9 (q k a b : Nat) (hk : k = 12*q+657)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :
    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧
    guess k a b 25 = G (6*k+25) := by
  have hs : 6*k = 72*q+3942 := by omega
  have ha₈ : a < 8 := by omega
  have hb₈ : b < 8 := by omega
  have hpos23 : 6*k+23 = 72*q+3965 := by omega
  have hpos24 : 6*k+24 = 72*q+3966 := by omega
  have hpos25 : 6*k+25 = 72*q+3967 := by omega
  have h0 : (abv q 12 655) = 0 :=
    affine_domain_union q 12 655 (by decide) (fun x => x = 0) (by decide)
  have h1 : (abv q 12 658) = 1 ∨ (abv q 12 658) = 2 ∨ (abv q 12 658) = 3 :=
    affine_domain_union q 12 658 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h2 : (abv q 12 659) = 0 :=
    affine_domain_union q 12 659 (by decide) (fun x => x = 0) (by decide)
  have h3 : (abv q 12 661) = 0 :=
    affine_domain_union q 12 661 (by decide) (fun x => x = 0) (by decide)
  have h4 : (abv q 18 985) = 0 :=
    affine_domain_union q 18 985 (by decide) (fun x => x = 0) (by decide)
  have h5 : (abv q 18 989) = 0 :=
    affine_domain_union q 18 989 (by decide) (fun x => x = 0) (by decide)
  have h6 : (abv q 18 991) = 0 :=
    affine_domain_union q 18 991 (by decide) (fun x => x = 0) (by decide)
  have h7 : (abv q 24 1313) = 0 :=
    affine_domain_union q 24 1313 (by decide) (fun x => x = 0) (by decide)
  have h8 : (abv q 24 1315) = 0 :=
    affine_domain_union q 24 1315 (by decide) (fun x => x = 0) (by decide)
  have h9 : (abv q 24 1316) = 1 ∨ (abv q 24 1316) = 2 :=
    affine_domain_union q 24 1316 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h10 : (abv q 24 1319) = 0 :=
    affine_domain_union q 24 1319 (by decide) (fun x => x = 0) (by decide)
  have h11 : (abv q 24 1321) = 0 :=
    affine_domain_union q 24 1321 (by decide) (fun x => x = 0) (by decide)
  have h12 : (abv q 36 1968) = 1 ∨ (abv q 36 1968) = 2 ∨ (abv q 36 1968) = 3 ∨ (abv q 36 1968) = 4 :=
    affine_domain_union q 36 1968 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h13 : (abv q 36 1970) = 1 ∨ (abv q 36 1970) = 2 :=
    affine_domain_union q 36 1970 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h14 : (abv q 36 1971) = 0 ∨ (abv q 36 1971) = 1 ∨ (abv q 36 1971) = 2 ∨ (abv q 36 1971) = 3 :=
    affine_domain_union q 36 1971 (by decide) (fun x => x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (by decide)
  have h15 : (abv q 36 1973) = 0 :=
    affine_domain_union q 36 1973 (by decide) (fun x => x = 0) (by decide)
  have h16 : (abv q 36 1975) = 0 :=
    affine_domain_union q 36 1975 (by decide) (fun x => x = 0) (by decide)
  have h17 : (abv q 36 1976) = 1 ∨ (abv q 36 1976) = 2 :=
    affine_domain_union q 36 1976 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h18 : (abv q 36 1979) = 0 :=
    affine_domain_union q 36 1979 (by decide) (fun x => x = 0) (by decide)
  have h19 : (abv q 36 1981) = 0 :=
    affine_domain_union q 36 1981 (by decide) (fun x => x = 0) (by decide)
  have h20 : (abv q 36 1985) = 0 :=
    affine_domain_union q 36 1985 (by decide) (fun x => x = 0) (by decide)
  have h21 : (abv q 6 329) = 0 :=
    affine_domain_union q 6 329 (by decide) (fun x => x = 0) (by decide)
  have h22 : (abv q 72 3947) = 0 :=
    affine_domain_union q 72 3947 (by decide) (fun x => x = 0) (by decide)
  have h23 : (abv q 72 3948) = 1 ∨ (abv q 72 3948) = 2 ∨ (abv q 72 3948) = 3 ∨ (abv q 72 3948) = 4 :=
    affine_domain_union q 72 3948 (by decide) (fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) (by decide)
  have h24 : (abv q 72 3949) = 0 :=
    affine_domain_union q 72 3949 (by decide) (fun x => x = 0) (by decide)
  have h25 : (abv q 72 3953) = 0 :=
    affine_domain_union q 72 3953 (by decide) (fun x => x = 0) (by decide)
  have h26 : (abv q 72 3955) = 0 :=
    affine_domain_union q 72 3955 (by decide) (fun x => x = 0) (by decide)
  have h27 : (abv q 72 3956) = 1 ∨ (abv q 72 3956) = 2 :=
    affine_domain_union q 72 3956 (by decide) (fun x => x = 1 ∨ x = 2) (by decide)
  have h28 : (abv q 72 3959) = 0 :=
    affine_domain_union q 72 3959 (by decide) (fun x => x = 0) (by decide)
  have h29 : (abv q 72 3961) = 0 :=
    affine_domain_union q 72 3961 (by decide) (fun x => x = 0) (by decide)
  have h30 : (abv q 72 3965) = 0 :=
    affine_domain_union q 72 3965 (by decide) (fun x => x = 0) (by decide)
  have h31 : (abv q 72 3967) = 0 :=
    affine_domain_union q 72 3967 (by decide) (fun x => x = 0) (by decide)
  have h32 : (gbv k a b 1) = 0 :=
    by simp [gbv, guess_one]
  have h33 : (gbv k a b 2) = 1 ∨ (gbv k a b 2) = 2 ∨ (gbv k a b 2) = 3 :=
    seedB k a b hb₁ hb₂
  have h34 : (abv q 12 657) = bmex (abv q 12 656) (abv q 12 654) 5 (abv q 4 219) :=
    affine_rec_loose q 12 657 (by decide)
  have h35 : (abv q 12 658) = bmex (abv q 12 657) (abv q 12 655) (abv q 6 329) 5 :=
    affine_rec_loose q 12 658 (by decide)
  have h36 : (abv q 18 988) = bmex (abv q 18 987) (abv q 18 985) (abv q 9 494) 5 :=
    affine_rec_loose q 18 988 (by decide)
  have h37 : (abv q 24 1316) = bmex (abv q 24 1315) (abv q 24 1313) (abv q 12 658) 5 :=
    affine_rec_loose q 24 1316 (by decide)
  have h38 : (abv q 24 1317) = bmex (abv q 24 1316) (abv q 24 1314) 5 (abv q 8 439) :=
    affine_rec_loose q 24 1317 (by decide)
  have h39 : (abv q 24 1318) = bmex (abv q 24 1317) (abv q 24 1315) (abv q 12 659) 5 :=
    affine_rec_loose q 24 1318 (by decide)
  have h40 : (abv q 24 1320) = bmex (abv q 24 1319) (abv q 24 1317) (abv q 12 660) (abv q 8 440) :=
    affine_rec_loose q 24 1320 (by decide)
  have h41 : (abv q 24 1322) = bmex (abv q 24 1321) (abv q 24 1319) (abv q 12 661) 5 :=
    affine_rec_loose q 24 1322 (by decide)
  have h42 : (abv q 36 1971) = bmex (abv q 36 1970) (abv q 36 1968) 5 (abv q 12 657) :=
    affine_rec_loose q 36 1971 (by decide)
  have h43 : (abv q 36 1974) = bmex (abv q 36 1973) (abv q 36 1971) (abv q 18 987) (abv q 12 658) :=
    affine_rec_loose q 36 1974 (by decide)
  have h44 : (abv q 36 1976) = bmex (abv q 36 1975) (abv q 36 1973) (abv q 18 988) 5 :=
    affine_rec_loose q 36 1976 (by decide)
  have h45 : (abv q 36 1977) = bmex (abv q 36 1976) (abv q 36 1974) 5 (abv q 12 659) :=
    affine_rec_loose q 36 1977 (by decide)
  have h46 : (abv q 36 1978) = bmex (abv q 36 1977) (abv q 36 1975) (abv q 18 989) 5 :=
    affine_rec_loose q 36 1978 (by decide)
  have h47 : (abv q 36 1980) = bmex (abv q 36 1979) (abv q 36 1977) (abv q 18 990) (abv q 12 660) :=
    affine_rec_loose q 36 1980 (by decide)
  have h48 : (abv q 36 1982) = bmex (abv q 36 1981) (abv q 36 1979) (abv q 18 991) 5 :=
    affine_rec_loose q 36 1982 (by decide)
  have h49 : (abv q 36 1983) = bmex (abv q 36 1982) (abv q 36 1980) 5 (abv q 12 661) :=
    affine_rec_loose q 36 1983 (by decide)
  have h50 : (abv q 72 3948) = bmex (abv q 72 3947) (abv q 72 3945) (abv q 36 1974) (abv q 24 1316) :=
    affine_rec_loose q 72 3948 (by decide)
  have h51 : (abv q 72 3950) = bmex (abv q 72 3949) (abv q 72 3947) (abv q 36 1975) 5 :=
    affine_rec_loose q 72 3950 (by decide)
  have h52 : (abv q 72 3951) = bmex (abv q 72 3950) (abv q 72 3948) 5 (abv q 24 1317) :=
    affine_rec_loose q 72 3951 (by decide)
  have h53 : (abv q 72 3954) = bmex (abv q 72 3953) (abv q 72 3951) (abv q 36 1977) (abv q 24 1318) :=
    affine_rec_loose q 72 3954 (by decide)
  have h54 : (abv q 72 3956) = bmex (abv q 72 3955) (abv q 72 3953) (abv q 36 1978) 5 :=
    affine_rec_loose q 72 3956 (by decide)
  have h55 : (abv q 72 3957) = bmex (abv q 72 3956) (abv q 72 3954) 5 (abv q 24 1319) :=
    affine_rec_loose q 72 3957 (by decide)
  have h56 : (abv q 72 3960) = bmex (abv q 72 3959) (abv q 72 3957) (abv q 36 1980) (abv q 24 1320) :=
    affine_rec_loose q 72 3960 (by decide)
  have h57 : (abv q 72 3962) = bmex (abv q 72 3961) (abv q 72 3959) (abv q 36 1981) 5 :=
    affine_rec_loose q 72 3962 (by decide)
  have h58 : (abv q 72 3963) = bmex (abv q 72 3962) (abv q 72 3960) 5 (abv q 24 1321) :=
    affine_rec_loose q 72 3963 (by decide)
  have h59 : (abv q 72 3966) = bmex (abv q 72 3965) (abv q 72 3963) (abv q 36 1983) (abv q 24 1322) :=
    affine_rec_loose q 72 3966 (by decide)
  have h60 : (gbv k a b 10) = bmex (gbv k a b 9) (gbv k a b 7) (abv q 36 1976) 5 :=
    guess_bv_rec q 72 3942 k a b 10 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h61 : (gbv k a b 11) = bmex (gbv k a b 10) (gbv k a b 8) 5 5 :=
    guess_bv_rec q 72 3942 k a b 11 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h62 : (gbv k a b 12) = bmex (gbv k a b 11) (gbv k a b 9) (abv q 36 1977) (abv q 24 1318) :=
    guess_bv_rec q 72 3942 k a b 12 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h63 : (gbv k a b 13) = bmex (gbv k a b 12) (gbv k a b 10) 5 5 :=
    guess_bv_rec q 72 3942 k a b 13 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h64 : (gbv k a b 14) = bmex (gbv k a b 13) (gbv k a b 11) (abv q 36 1978) 5 :=
    guess_bv_rec q 72 3942 k a b 14 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h65 : (gbv k a b 15) = bmex (gbv k a b 14) (gbv k a b 12) 5 (abv q 24 1319) :=
    guess_bv_rec q 72 3942 k a b 15 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h66 : (gbv k a b 16) = bmex (gbv k a b 15) (gbv k a b 13) (abv q 36 1979) 5 :=
    guess_bv_rec q 72 3942 k a b 16 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h67 : (gbv k a b 17) = bmex (gbv k a b 16) (gbv k a b 14) 5 5 :=
    guess_bv_rec q 72 3942 k a b 17 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h68 : (gbv k a b 18) = bmex (gbv k a b 17) (gbv k a b 15) (abv q 36 1980) (abv q 24 1320) :=
    guess_bv_rec q 72 3942 k a b 18 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h69 : (gbv k a b 19) = bmex (gbv k a b 18) (gbv k a b 16) 5 5 :=
    guess_bv_rec q 72 3942 k a b 19 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h70 : (gbv k a b 20) = bmex (gbv k a b 19) (gbv k a b 17) (abv q 36 1981) 5 :=
    guess_bv_rec q 72 3942 k a b 20 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h71 : (gbv k a b 21) = bmex (gbv k a b 20) (gbv k a b 18) 5 (abv q 24 1321) :=
    guess_bv_rec q 72 3942 k a b 21 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h72 : (gbv k a b 22) = bmex (gbv k a b 21) (gbv k a b 19) (abv q 36 1982) 5 :=
    guess_bv_rec q 72 3942 k a b 22 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h73 : (gbv k a b 23) = bmex (gbv k a b 22) (gbv k a b 20) 5 5 :=
    guess_bv_rec q 72 3942 k a b 23 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h74 : (gbv k a b 24) = bmex (gbv k a b 23) (gbv k a b 21) (abv q 36 1983) (abv q 24 1322) :=
    guess_bv_rec q 72 3942 k a b 24 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h75 : (gbv k a b 25) = bmex (gbv k a b 24) (gbv k a b 22) 5 5 :=
    guess_bv_rec q 72 3942 k a b 25 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h76 : (gbv k a b 4) = bmex (gbv k a b 3) (gbv k a b 1) (abv q 36 1973) 5 :=
    guess_bv_rec q 72 3942 k a b 4 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h77 : (gbv k a b 5) = bmex (gbv k a b 4) (gbv k a b 2) 5 5 :=
    guess_bv_rec q 72 3942 k a b 5 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h78 : (gbv k a b 6) = bmex (gbv k a b 5) (gbv k a b 3) (abv q 36 1974) (abv q 24 1316) :=
    guess_bv_rec q 72 3942 k a b 6 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h79 : (gbv k a b 7) = bmex (gbv k a b 6) (gbv k a b 4) 5 5 :=
    guess_bv_rec q 72 3942 k a b 7 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h80 : (gbv k a b 8) = bmex (gbv k a b 7) (gbv k a b 5) (abv q 36 1975) 5 :=
    guess_bv_rec q 72 3942 k a b 8 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have h81 : (gbv k a b 9) = bmex (gbv k a b 8) (gbv k a b 6) 5 (abv q 24 1317) :=
    guess_bv_rec q 72 3942 k a b 9 hs ha₈ hb₈ (by decide) (by decide) (by decide)
  have equal := circuit_12_9
    (abv q 12 654) (abv q 12 655) (abv q 12 656) (abv q 12 657) (abv q 12 658)
    (abv q 12 659) (abv q 12 660) (abv q 12 661) (abv q 18 985) (abv q 18 987)
    (abv q 18 988) (abv q 18 989) (abv q 18 990) (abv q 18 991) (abv q 24 1313)
    (abv q 24 1314) (abv q 24 1315) (abv q 24 1316) (abv q 24 1317) (abv q 24 1318)
    (abv q 24 1319) (abv q 24 1320) (abv q 24 1321) (abv q 24 1322) (abv q 36 1968)
    (abv q 36 1970) (abv q 36 1971) (abv q 36 1973) (abv q 36 1974) (abv q 36 1975)
    (abv q 36 1976) (abv q 36 1977) (abv q 36 1978) (abv q 36 1979) (abv q 36 1980)
    (abv q 36 1981) (abv q 36 1982) (abv q 36 1983) (abv q 36 1985) (abv q 4 219)
    (abv q 6 329) (abv q 72 3945) (abv q 72 3947) (abv q 72 3948) (abv q 72 3949)
    (abv q 72 3950) (abv q 72 3951) (abv q 72 3953) (abv q 72 3954) (abv q 72 3955)
    (abv q 72 3956) (abv q 72 3957) (abv q 72 3959) (abv q 72 3960) (abv q 72 3961)
    (abv q 72 3962) (abv q 72 3963) (abv q 72 3965) (abv q 72 3966) (abv q 72 3967)
    (abv q 8 439) (abv q 8 440) (abv q 9 494) (gbv k a b 10) (gbv k a b 11)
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
    h80 h81
  have out23 := decode q 72 3965 k a b 23 ha₈ hb₈ hpos23 equal.1
  have out24 := decode q 72 3966 k a b 24 ha₈ hb₈ hpos24 equal.2.1
  have out25 := decode q 72 3967 k a b 25 ha₈ hb₈ hpos25 equal.2.2
  exact ⟨out23,out24,out25⟩

end IMark
