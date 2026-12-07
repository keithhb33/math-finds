import SmallBlock0
import SmallBlock1
import SmallBlock2
import SmallBlock3
import SmallBlock4
import SmallBlock5
import SmallBlock6
import SmallBlock7
import SmallBlock8

namespace IMark.Small

private theorem seed_at (k : Nat) (h0 : 0 < k) (h1 : k < 648) : allSeeds k = true := by
  by_cases h321 : k < 321
  · by_cases h161 : k < 161
    · by_cases h81 : k < 81
      · by_cases h41 : k < 41
        · by_cases h17 : k < 17
          · by_cases h9 : k < 9
            · have hc := of_allBelow _ checked1 (k-1) (by omega)
              simpa only [show k-1+1=k by omega] using hc
            · have hc := of_allBelow _ checked9 (k-9) (by omega)
              simpa only [show k-9+9=k by omega] using hc
          · by_cases h25 : k < 25
            · have hc := of_allBelow _ checked17 (k-17) (by omega)
              simpa only [show k-17+17=k by omega] using hc
            · by_cases h33 : k < 33
              · have hc := of_allBelow _ checked25 (k-25) (by omega)
                simpa only [show k-25+25=k by omega] using hc
              · have hc := of_allBelow _ checked33 (k-33) (by omega)
                simpa only [show k-33+33=k by omega] using hc
        · by_cases h57 : k < 57
          · by_cases h49 : k < 49
            · have hc := of_allBelow _ checked41 (k-41) (by omega)
              simpa only [show k-41+41=k by omega] using hc
            · have hc := of_allBelow _ checked49 (k-49) (by omega)
              simpa only [show k-49+49=k by omega] using hc
          · by_cases h65 : k < 65
            · have hc := of_allBelow _ checked57 (k-57) (by omega)
              simpa only [show k-57+57=k by omega] using hc
            · by_cases h73 : k < 73
              · have hc := of_allBelow _ checked65 (k-65) (by omega)
                simpa only [show k-65+65=k by omega] using hc
              · have hc := of_allBelow _ checked73 (k-73) (by omega)
                simpa only [show k-73+73=k by omega] using hc
      · by_cases h121 : k < 121
        · by_cases h97 : k < 97
          · by_cases h89 : k < 89
            · have hc := of_allBelow _ checked81 (k-81) (by omega)
              simpa only [show k-81+81=k by omega] using hc
            · have hc := of_allBelow _ checked89 (k-89) (by omega)
              simpa only [show k-89+89=k by omega] using hc
          · by_cases h105 : k < 105
            · have hc := of_allBelow _ checked97 (k-97) (by omega)
              simpa only [show k-97+97=k by omega] using hc
            · by_cases h113 : k < 113
              · have hc := of_allBelow _ checked105 (k-105) (by omega)
                simpa only [show k-105+105=k by omega] using hc
              · have hc := of_allBelow _ checked113 (k-113) (by omega)
                simpa only [show k-113+113=k by omega] using hc
        · by_cases h137 : k < 137
          · by_cases h129 : k < 129
            · have hc := of_allBelow _ checked121 (k-121) (by omega)
              simpa only [show k-121+121=k by omega] using hc
            · have hc := of_allBelow _ checked129 (k-129) (by omega)
              simpa only [show k-129+129=k by omega] using hc
          · by_cases h145 : k < 145
            · have hc := of_allBelow _ checked137 (k-137) (by omega)
              simpa only [show k-137+137=k by omega] using hc
            · by_cases h153 : k < 153
              · have hc := of_allBelow _ checked145 (k-145) (by omega)
                simpa only [show k-145+145=k by omega] using hc
              · have hc := of_allBelow _ checked153 (k-153) (by omega)
                simpa only [show k-153+153=k by omega] using hc
    · by_cases h241 : k < 241
      · by_cases h201 : k < 201
        · by_cases h177 : k < 177
          · by_cases h169 : k < 169
            · have hc := of_allBelow _ checked161 (k-161) (by omega)
              simpa only [show k-161+161=k by omega] using hc
            · have hc := of_allBelow _ checked169 (k-169) (by omega)
              simpa only [show k-169+169=k by omega] using hc
          · by_cases h185 : k < 185
            · have hc := of_allBelow _ checked177 (k-177) (by omega)
              simpa only [show k-177+177=k by omega] using hc
            · by_cases h193 : k < 193
              · have hc := of_allBelow _ checked185 (k-185) (by omega)
                simpa only [show k-185+185=k by omega] using hc
              · have hc := of_allBelow _ checked193 (k-193) (by omega)
                simpa only [show k-193+193=k by omega] using hc
        · by_cases h217 : k < 217
          · by_cases h209 : k < 209
            · have hc := of_allBelow _ checked201 (k-201) (by omega)
              simpa only [show k-201+201=k by omega] using hc
            · have hc := of_allBelow _ checked209 (k-209) (by omega)
              simpa only [show k-209+209=k by omega] using hc
          · by_cases h225 : k < 225
            · have hc := of_allBelow _ checked217 (k-217) (by omega)
              simpa only [show k-217+217=k by omega] using hc
            · by_cases h233 : k < 233
              · have hc := of_allBelow _ checked225 (k-225) (by omega)
                simpa only [show k-225+225=k by omega] using hc
              · have hc := of_allBelow _ checked233 (k-233) (by omega)
                simpa only [show k-233+233=k by omega] using hc
      · by_cases h281 : k < 281
        · by_cases h257 : k < 257
          · by_cases h249 : k < 249
            · have hc := of_allBelow _ checked241 (k-241) (by omega)
              simpa only [show k-241+241=k by omega] using hc
            · have hc := of_allBelow _ checked249 (k-249) (by omega)
              simpa only [show k-249+249=k by omega] using hc
          · by_cases h265 : k < 265
            · have hc := of_allBelow _ checked257 (k-257) (by omega)
              simpa only [show k-257+257=k by omega] using hc
            · by_cases h273 : k < 273
              · have hc := of_allBelow _ checked265 (k-265) (by omega)
                simpa only [show k-265+265=k by omega] using hc
              · have hc := of_allBelow _ checked273 (k-273) (by omega)
                simpa only [show k-273+273=k by omega] using hc
        · by_cases h297 : k < 297
          · by_cases h289 : k < 289
            · have hc := of_allBelow _ checked281 (k-281) (by omega)
              simpa only [show k-281+281=k by omega] using hc
            · have hc := of_allBelow _ checked289 (k-289) (by omega)
              simpa only [show k-289+289=k by omega] using hc
          · by_cases h305 : k < 305
            · have hc := of_allBelow _ checked297 (k-297) (by omega)
              simpa only [show k-297+297=k by omega] using hc
            · by_cases h313 : k < 313
              · have hc := of_allBelow _ checked305 (k-305) (by omega)
                simpa only [show k-305+305=k by omega] using hc
              · have hc := of_allBelow _ checked313 (k-313) (by omega)
                simpa only [show k-313+313=k by omega] using hc
  · by_cases h481 : k < 481
    · by_cases h401 : k < 401
      · by_cases h361 : k < 361
        · by_cases h337 : k < 337
          · by_cases h329 : k < 329
            · have hc := of_allBelow _ checked321 (k-321) (by omega)
              simpa only [show k-321+321=k by omega] using hc
            · have hc := of_allBelow _ checked329 (k-329) (by omega)
              simpa only [show k-329+329=k by omega] using hc
          · by_cases h345 : k < 345
            · have hc := of_allBelow _ checked337 (k-337) (by omega)
              simpa only [show k-337+337=k by omega] using hc
            · by_cases h353 : k < 353
              · have hc := of_allBelow _ checked345 (k-345) (by omega)
                simpa only [show k-345+345=k by omega] using hc
              · have hc := of_allBelow _ checked353 (k-353) (by omega)
                simpa only [show k-353+353=k by omega] using hc
        · by_cases h377 : k < 377
          · by_cases h369 : k < 369
            · have hc := of_allBelow _ checked361 (k-361) (by omega)
              simpa only [show k-361+361=k by omega] using hc
            · have hc := of_allBelow _ checked369 (k-369) (by omega)
              simpa only [show k-369+369=k by omega] using hc
          · by_cases h385 : k < 385
            · have hc := of_allBelow _ checked377 (k-377) (by omega)
              simpa only [show k-377+377=k by omega] using hc
            · by_cases h393 : k < 393
              · have hc := of_allBelow _ checked385 (k-385) (by omega)
                simpa only [show k-385+385=k by omega] using hc
              · have hc := of_allBelow _ checked393 (k-393) (by omega)
                simpa only [show k-393+393=k by omega] using hc
      · by_cases h441 : k < 441
        · by_cases h417 : k < 417
          · by_cases h409 : k < 409
            · have hc := of_allBelow _ checked401 (k-401) (by omega)
              simpa only [show k-401+401=k by omega] using hc
            · have hc := of_allBelow _ checked409 (k-409) (by omega)
              simpa only [show k-409+409=k by omega] using hc
          · by_cases h425 : k < 425
            · have hc := of_allBelow _ checked417 (k-417) (by omega)
              simpa only [show k-417+417=k by omega] using hc
            · by_cases h433 : k < 433
              · have hc := of_allBelow _ checked425 (k-425) (by omega)
                simpa only [show k-425+425=k by omega] using hc
              · have hc := of_allBelow _ checked433 (k-433) (by omega)
                simpa only [show k-433+433=k by omega] using hc
        · by_cases h457 : k < 457
          · by_cases h449 : k < 449
            · have hc := of_allBelow _ checked441 (k-441) (by omega)
              simpa only [show k-441+441=k by omega] using hc
            · have hc := of_allBelow _ checked449 (k-449) (by omega)
              simpa only [show k-449+449=k by omega] using hc
          · by_cases h465 : k < 465
            · have hc := of_allBelow _ checked457 (k-457) (by omega)
              simpa only [show k-457+457=k by omega] using hc
            · by_cases h473 : k < 473
              · have hc := of_allBelow _ checked465 (k-465) (by omega)
                simpa only [show k-465+465=k by omega] using hc
              · have hc := of_allBelow _ checked473 (k-473) (by omega)
                simpa only [show k-473+473=k by omega] using hc
    · by_cases h561 : k < 561
      · by_cases h521 : k < 521
        · by_cases h497 : k < 497
          · by_cases h489 : k < 489
            · have hc := of_allBelow _ checked481 (k-481) (by omega)
              simpa only [show k-481+481=k by omega] using hc
            · have hc := of_allBelow _ checked489 (k-489) (by omega)
              simpa only [show k-489+489=k by omega] using hc
          · by_cases h505 : k < 505
            · have hc := of_allBelow _ checked497 (k-497) (by omega)
              simpa only [show k-497+497=k by omega] using hc
            · by_cases h513 : k < 513
              · have hc := of_allBelow _ checked505 (k-505) (by omega)
                simpa only [show k-505+505=k by omega] using hc
              · have hc := of_allBelow _ checked513 (k-513) (by omega)
                simpa only [show k-513+513=k by omega] using hc
        · by_cases h537 : k < 537
          · by_cases h529 : k < 529
            · have hc := of_allBelow _ checked521 (k-521) (by omega)
              simpa only [show k-521+521=k by omega] using hc
            · have hc := of_allBelow _ checked529 (k-529) (by omega)
              simpa only [show k-529+529=k by omega] using hc
          · by_cases h545 : k < 545
            · have hc := of_allBelow _ checked537 (k-537) (by omega)
              simpa only [show k-537+537=k by omega] using hc
            · by_cases h553 : k < 553
              · have hc := of_allBelow _ checked545 (k-545) (by omega)
                simpa only [show k-545+545=k by omega] using hc
              · have hc := of_allBelow _ checked553 (k-553) (by omega)
                simpa only [show k-553+553=k by omega] using hc
      · by_cases h601 : k < 601
        · by_cases h577 : k < 577
          · by_cases h569 : k < 569
            · have hc := of_allBelow _ checked561 (k-561) (by omega)
              simpa only [show k-561+561=k by omega] using hc
            · have hc := of_allBelow _ checked569 (k-569) (by omega)
              simpa only [show k-569+569=k by omega] using hc
          · by_cases h585 : k < 585
            · have hc := of_allBelow _ checked577 (k-577) (by omega)
              simpa only [show k-577+577=k by omega] using hc
            · by_cases h593 : k < 593
              · have hc := of_allBelow _ checked585 (k-585) (by omega)
                simpa only [show k-585+585=k by omega] using hc
              · have hc := of_allBelow _ checked593 (k-593) (by omega)
                simpa only [show k-593+593=k by omega] using hc
        · by_cases h625 : k < 625
          · by_cases h609 : k < 609
            · have hc := of_allBelow _ checked601 (k-601) (by omega)
              simpa only [show k-601+601=k by omega] using hc
            · by_cases h617 : k < 617
              · have hc := of_allBelow _ checked609 (k-609) (by omega)
                simpa only [show k-609+609=k by omega] using hc
              · have hc := of_allBelow _ checked617 (k-617) (by omega)
                simpa only [show k-617+617=k by omega] using hc
          · by_cases h633 : k < 633
            · have hc := of_allBelow _ checked625 (k-625) (by omega)
              simpa only [show k-625+625=k by omega] using hc
            · by_cases h641 : k < 641
              · have hc := of_allBelow _ checked633 (k-633) (by omega)
                simpa only [show k-633+633=k by omega] using hc
              · have hc := of_allBelow _ checked641 (k-641) (by omega)
                simpa only [show k-641+641=k by omega] using hc

/-- Every legal restricted seed in the finite prefix copies the corresponding
genuine triple by offsets 23, 24, 25. -/
theorem small_cert23 (k a b j : Nat) (hk1 : 0 < k) (hk2 : k < 648)
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb3 : b ≤ 3)
    (hlo : 23 ≤ j) (hhi : j ≤ 25) : guess k a b j = G (6*k+j) := by
  have h := seed_at k hk1 hk2
  have ha := of_allBelow _ h (a-1) (by omega)
  have hb := of_allBelow _ ha (b-1) (by omega)
  change (encodedWalk k (a-1+1) (b-1+1) 23 == _) = true at hb
  rw [show a-1+1 = a by omega, show b-1+1 = b by omega, beq_iff_eq,
    encoded_spec _ _ _ _ hk2 (by omega) (by omega) (by decide)] at hb
  obtain ⟨h1,h2,h3⟩ := walk_bounded k a b 23 (by omega) (by omega)
  have h4 := val_lt_five (6*k+23) (by omega)
  have h5 := val_lt_five (6*k+24) (by omega)
  have h6 := val_lt_five (6*k+25) (by omega)
  unfold encode at hb
  have ht : walk k a b 23 = (val (6*k+23),val (6*k+24),val (6*k+25)) := by
    apply Prod.ext
    · change _ = val (6*k+23); omega
    · apply Prod.ext <;> dsimp only <;> omega
  rw [walk_spec _ _ _ _ hk2 (by decide), val_spec (6*k+23) (by omega),
    val_spec (6*k+24) (by omega), val_spec (6*k+25) (by omega)] at ht
  rcases (show j=23 ∨ j=24 ∨ j=25 by omega) with h | h | h
  · subst j; exact congrArg Prod.fst ht
  · subst j; exact congrArg (fun t => t.2.1) ht
  · subst j; exact congrArg (fun t => t.2.2) ht

/-- The bound in the published question follows from the stronger cutoff of 23. -/
theorem small_cert (k a b j : Nat) (hk1 : 0 < k) (hk2 : k < 648)
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb3 : b ≤ 3)
    (hlo : 26 ≤ j) (_hhi : j ≤ 28) : guess k a b j = G (6*k+j) := by
  have hq := fun i => small_cert23 k a b i hk1 hk2 ha1 ha4 hb1 hb3
  exact after_three k a b 23 (hq 23 (by decide) (by decide))
    (hq 24 (by decide) (by decide)) (hq 25 (by decide) (by decide)) j (by omega)

end IMark.Small
