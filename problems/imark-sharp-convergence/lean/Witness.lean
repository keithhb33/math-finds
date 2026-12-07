import Affine
import Anchor

/-! A sparse, kernel-checked certificate locating the last possible failure
of restricted convergence. Each row follows either from the Grundy recurrence,
from the proved residue bounds, or from the proved arithmetic anchor. -/
namespace IMark.Witness

private def possible (lookup : Nat → Option Nat) (n : Nat) : List Nat :=
  match lookup n with
  | some v => [v]
  | none => if 18 ≤ n then (List.range 5).filter (fun v => decide (allowed n v))
            else List.range 5

private theorem possible_sound (lookup : Nat → Option Nat) (n : Nat) (hs : ∀ v, lookup n = some v → G n = v) : G n ∈ possible lookup n := by
  have hmax : G n < 5 := by
    rw [G]; split
    · decide
    · unfold mex4; dsimp only
      repeat' split
      all_goals decide
  unfold possible
  split
  · rename_i v hv
    simp [hs v hv]
  · split
    · rename_i h; simp [hmax, bounds n h]
    · simp [hmax]

private def mexCheck (v : Nat) (a b c d : List Nat) : Bool :=
  a.all (fun x => b.all (fun y => c.all (fun z => d.all (fun t => mex4 x y z t == v))))

private theorem mexCheck_sound {v x y z t : Nat} {a b c d : List Nat}
    (h : mexCheck v a b c d) (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ c) (ht : t ∈ d) :
    mex4 x y z t = v := by
  unfold mexCheck at h
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h x hx) y hy) z hz) t ht)

private def check (lookup : Nat → Option Nat) (n v : Nat) : Bool :=
  if n=0 then v==0
  else if 18 ≤ n ∧ (n%6=1 ∨ n%6=5) then v==0
  else if 63 ≤ n ∧ n%54=9 then v==0
  else if 63 ≤ n ∧ n%54=10 then mexCheck v [0] [0] (possible lookup (n/2)) [5]
  else mexCheck v (possible lookup (n-1)) (if 3 ≤ n then possible lookup (n-3) else [5])
    (if n%2=0 then possible lookup (n/2) else [5]) (if n%3=0 then possible lookup (n/3) else [5])

private theorem check_sound (lookup : Nat → Option Nat) (n v : Nat)
    (hs : ∀ m, m < n → ∀ u, lookup m = some u → G m = u) (h : check lookup n v) : G n = v := by
  unfold check at h
  split at h
  · rename_i hz; subst n; rw [G]; simpa using (beq_iff_eq.mp h).symm
  split at h
  · rename_i hz; have hb := bounds n hz.1
    rw [beq_iff_eq.mp h]; simpa [allowed, hz.2] using hb
  split at h
  · rename_i hz
    have he : n = 54*(n/54)+9 := by omega
    have ha := congrArg Prod.fst (anchor_triple (n/54) (by omega))
    change G (54*(n/54)+9) = 0 at ha
    rw [← he] at ha; exact ha.trans (beq_iff_eq.mp h).symm
  split at h
  · rename_i hz
    have he : n = 54*(n/54)+10 := by omega
    have ha := congrArg (fun t => t.2.1) (anchor_triple (n/54) (by omega))
    change G (54*(n/54)+10) = mex4 0 0 (G ((54*(n/54)+10)/2)) 5 at ha
    rw [← he] at ha
    exact ha.trans (mexCheck_sound h (by simp) (by simp) (possible_sound _ _ (hs _ (by omega))) (by simp))
  rw [G]; simp only [show ¬n=0 by assumption, if_false]
  apply mexCheck_sound h (possible_sound _ _ (hs _ (by omega)))
  all_goals split <;> first | exact possible_sound _ _ (hs _ (by omega)) | simp_all

private inductive Tree where
  | empty
  | node (left : Tree) (n v : Nat) (right : Tree)

private def findValue : Tree → Nat → Option Nat
  | .empty, _ => none
  | .node left n v right, k =>
    if k=n then some v else if k<n then findValue left k else findValue right k

private def every (p : Nat → Nat → Bool) : Tree → Bool
  | .empty => true
  | .node left n v right => p n v && every p left && every p right

private theorem of_every {p : Nat → Nat → Bool} (t : Tree) (h : every p t) (n v : Nat)
    (hv : findValue t n = some v) : p n v = true := by
  induction t with
  | empty => simp [findValue] at hv
  | node left i w right ihL ihR =>
    simp only [every, Bool.and_eq_true] at h
    simp only [findValue] at hv
    split at hv
    · rename_i eq; subst i; simp_all
    · split at hv
      · exact ihL h.1.2 hv
      · exact ihR h.2 hv

private theorem certified_table (t : Tree) (allOK : every (check (findValue t)) t) :
    ∀ n v, findValue t n = some v → G n = v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv
    exact check_sound (findValue t) n v ih (of_every t allOK n v hv)

private def valuesLLLLL : Tree := (.node (.node (.node (.node (.node .empty 0 0 .empty) 1 1 .empty) 2 0 (.node (.node .empty 3 2 .empty) 4 3 .empty)) 5 1 (.node (.node (.node .empty 6 3 .empty) 7 0 .empty) 8 2 (.node .empty 9 0 .empty))) 10 2 (.node (.node (.node (.node .empty 11 0 .empty) 12 1 .empty) 13 0 (.node .empty 14 1 .empty)) 15 0 (.node (.node (.node .empty 16 1 .empty) 17 0 .empty) 18 1 (.node .empty 20 1 .empty))))
private def valuesLLLLR : Tree := (.node (.node (.node (.node (.node .empty 22 1 .empty) 24 3 .empty) 26 1 (.node (.node .empty 27 2 .empty) 28 3 .empty)) 30 1 (.node (.node (.node .empty 32 2 .empty) 33 3 .empty) 34 1 (.node .empty 36 2 .empty))) 38 1 (.node (.node (.node (.node .empty 39 3 .empty) 40 2 .empty) 42 4 (.node .empty 44 2 .empty)) 45 1 (.node (.node (.node .empty 46 2 .empty) 48 2 .empty) 50 1 (.node .empty 51 3 .empty))))
private def valuesLLLL : Tree := (.node valuesLLLLL 21 2 valuesLLLLR)
private def valuesLLLRL : Tree := (.node (.node (.node (.node (.node .empty 54 4 .empty) 56 1 .empty) 57 2 (.node (.node .empty 58 1 .empty) 59 0 .empty)) 60 3 (.node (.node (.node .empty 62 1 .empty) 63 0 .empty) 64 1 (.node .empty 66 2 .empty))) 68 2 (.node (.node (.node (.node .empty 69 1 .empty) 70 2 .empty) 72 4 (.node .empty 74 1 .empty)) 75 2 (.node (.node (.node .empty 76 3 .empty) 78 4 .empty) 80 1 (.node .empty 81 0 .empty))))
private def valuesLLLRR : Tree := (.node (.node (.node (.node (.node .empty 84 1 .empty) 86 1 .empty) 87 2 (.node .empty 88 1 .empty)) 90 3 (.node (.node (.node .empty 92 1 .empty) 93 2 .empty) 94 1 (.node .empty 96 1 .empty))) 98 1 (.node (.node (.node (.node .empty 99 0 .empty) 102 2 .empty) 104 1 (.node .empty 105 3 .empty)) 106 1 (.node (.node (.node .empty 108 1 .empty) 110 1 .empty) 111 2 (.node .empty 112 3 .empty))))
private def valuesLLLR : Tree := (.node valuesLLLRL 82 1 valuesLLLRR)
private def valuesLLL : Tree := (.node valuesLLLL 52 2 valuesLLLR)
private def valuesLLRLL : Tree := (.node (.node (.node (.node (.node .empty 116 2 .empty) 117 0 .empty) 118 1 (.node (.node .empty 120 1 .empty) 122 1 .empty)) 123 2 (.node (.node (.node .empty 124 3 .empty) 126 1 .empty) 128 2 (.node .empty 129 3 .empty))) 132 1 (.node (.node (.node (.node .empty 134 1 .empty) 135 0 .empty) 136 1 (.node .empty 138 3 .empty)) 140 1 (.node (.node (.node .empty 141 2 .empty) 142 1 .empty) 144 1 (.node .empty 146 1 .empty))))
private def valuesLLRLR : Tree := (.node (.node (.node (.node (.node .empty 153 0 .empty) 156 1 .empty) 158 1 (.node .empty 159 2 .empty)) 160 3 (.node (.node (.node .empty 162 1 .empty) 164 2 .empty) 165 3 (.node .empty 168 2 .empty))) 171 0 (.node (.node (.node (.node .empty 172 2 .empty) 174 3 .empty) 176 2 (.node .empty 177 1 .empty)) 178 2 (.node (.node (.node .empty 180 2 .empty) 182 1 .empty) 183 3 (.node .empty 184 2 .empty))))
private def valuesLLRL : Tree := (.node valuesLLRLL 147 2 valuesLLRLR)
private def valuesLLRRL : Tree := (.node (.node (.node (.node (.node .empty 188 2 .empty) 189 1 .empty) 190 2 (.node (.node .empty 192 2 .empty) 194 1 .empty)) 195 3 (.node (.node (.node .empty 196 2 .empty) 207 0 .empty) 210 1 (.node .empty 212 2 .empty))) 213 3 (.node (.node (.node (.node .empty 214 1 .empty) 216 2 .empty) 218 1 (.node .empty 219 3 .empty)) 220 2 (.node (.node (.node .empty 221 0 .empty) 225 0 .empty) 228 1 (.node .empty 230 1 .empty))))
private def valuesLLRRR : Tree := (.node (.node (.node (.node (.node .empty 234 1 .empty) 236 2 .empty) 237 3 (.node .empty 240 2 .empty)) 242 1 (.node (.node (.node .empty 243 3 .empty) 244 2 .empty) 246 4 (.node .empty 248 1 .empty))) 261 0 (.node (.node (.node (.node .empty 264 2 .empty) 266 1 .empty) 267 3 (.node .empty 268 2 .empty)) 270 1 (.node (.node (.node .empty 272 2 .empty) 273 3 .empty) 275 0 (.node .empty 276 2 .empty))))
private def valuesLLRR : Tree := (.node valuesLLRRL 231 2 valuesLLRRR)
private def valuesLLR : Tree := (.node valuesLLRL 186 4 valuesLLRR)
private def valuesLL : Tree := (.node valuesLLL 114 3 valuesLLR)
private def valuesLRLLL : Tree := (.node (.node (.node (.node (.node .empty 279 0 .empty) 280 2 .empty) 282 3 (.node (.node .empty 284 2 .empty) 285 1 .empty)) 286 2 (.node (.node (.node .empty 288 2 .empty) 290 1 .empty) 291 3 (.node .empty 292 2 .empty))) 294 4 (.node (.node (.node (.node .empty 315 0 .empty) 318 3 .empty) 320 1 (.node .empty 321 2 .empty)) 322 1 (.node (.node (.node .empty 324 3 .empty) 326 1 .empty) 327 2 (.node .empty 328 1 .empty))))
private def valuesLRLLR : Tree := (.node (.node (.node (.node (.node .empty 330 4 .empty) 333 0 .empty) 336 1 (.node (.node .empty 338 1 .empty) 339 2 .empty)) 342 1 (.node (.node (.node .empty 344 1 .empty) 345 2 .empty) 348 1 (.node .empty 350 1 .empty))) 351 2 (.node (.node (.node (.node .empty 354 3 .empty) 356 1 .empty) 357 2 (.node .empty 360 3 .empty)) 362 1 (.node (.node (.node .empty 363 2 .empty) 364 3 .empty) 366 4 (.node .empty 368 1 .empty))))
private def valuesLRLL : Tree := (.node valuesLRLLL 329 0 valuesLRLLR)
private def valuesLRLRL : Tree := (.node (.node (.node (.node (.node .empty 370 1 .empty) 372 1 .empty) 423 0 (.node (.node .empty 426 2 .empty) 428 2 .empty)) 429 1 (.node (.node (.node .empty 430 2 .empty) 432 3 .empty) 434 1 (.node .empty 435 2 .empty))) 436 3 (.node (.node (.node (.node .empty 437 0 .empty) 438 4 .empty) 440 1 (.node .empty 441 0 .empty)) 442 1 (.node (.node (.node .empty 477 0 .empty) 480 1 .empty) 482 1 (.node .empty 483 2 .empty))))
private def valuesLRLRR : Tree := (.node (.node (.node (.node (.node .empty 486 4 .empty) 488 1 .empty) 489 2 (.node .empty 490 1 .empty)) 491 0 (.node (.node (.node .empty 492 1 .empty) 494 1 .empty) 495 0 (.node .empty 496 2 .empty))) 531 0 (.node (.node (.node (.node .empty 534 1 .empty) 536 1 .empty) 537 2 (.node .empty 540 3 .empty)) 542 1 (.node (.node (.node .empty 543 2 .empty) 546 4 .empty) 549 0 (.node .empty 550 1 .empty))))
private def valuesLRLR : Tree := (.node valuesLRLRL 484 3 valuesLRLRR)
private def valuesLRL : Tree := (.node valuesLRLL 369 0 valuesLRLR)
private def valuesLRRLL : Tree := (.node (.node (.node (.node (.node .empty 554 1 .empty) 555 2 .empty) 556 3 (.node (.node .empty 558 1 .empty) 560 1 .empty)) 567 0 (.node (.node (.node .empty 570 3 .empty) 572 1 .empty) 573 2 (.node .empty 576 1 .empty))) 578 1 (.node (.node (.node (.node .empty 579 2 .empty) 580 3 .empty) 582 4 (.node .empty 584 1 .empty)) 585 0 (.node (.node (.node .empty 586 1 .empty) 588 1 .empty) 590 1 (.node .empty 639 0 .empty))))
private def valuesLRRLR : Tree := (.node (.node (.node (.node (.node .empty 644 2 .empty) 645 1 .empty) 648 4 (.node .empty 650 1 .empty)) 651 2 (.node (.node (.node .empty 652 3 .empty) 654 3 .empty) 656 2 (.node .empty 657 0 .empty))) 658 1 (.node (.node (.node (.node .empty 660 1 .empty) 662 1 .empty) 663 2 (.node .empty 729 0 .empty)) 732 1 (.node (.node (.node .empty 734 1 .empty) 735 2 .empty) 736 3 (.node .empty 738 1 .empty))))
private def valuesLRRL : Tree := (.node valuesLRRLL 642 3 valuesLRRLR)
private def valuesLRRRL : Tree := (.node (.node (.node (.node (.node .empty 741 3 .empty) 742 1 .empty) 744 2 (.node (.node .empty 746 1 .empty) 855 0 .empty)) 858 3 (.node (.node (.node .empty 860 1 .empty) 861 2 .empty) 864 1 (.node .empty 866 1 .empty))) 867 2 (.node (.node (.node (.node .empty 870 3 .empty) 873 0 .empty) 874 1 (.node .empty 876 1 .empty)) 878 1 (.node (.node (.node .empty 879 2 .empty) 880 3 .empty) 882 1 (.node .empty 884 2 .empty))))
private def valuesLRRRR : Tree := (.node (.node (.node (.node (.node .empty 963 0 .empty) 966 3 .empty) 968 1 (.node .empty 969 2 .empty)) 972 1 (.node (.node (.node .empty 974 1 .empty) 975 2 .empty) 978 3 (.node .empty 981 0 .empty))) 982 1 (.node (.node (.node (.node .empty 984 2 .empty) 986 1 .empty) 987 3 (.node .empty 988 2 .empty)) 990 1 (.node (.node (.node .empty 992 1 .empty) 993 2 .empty) 994 1 (.node .empty 1089 0 .empty))))
private def valuesLRRR : Tree := (.node valuesLRRRL 885 3 valuesLRRRR)
private def valuesLRR : Tree := (.node valuesLRRL 740 2 valuesLRRR)
private def valuesLR : Tree := (.node valuesLRL 552 1 valuesLRR)
private def valuesL : Tree := (.node valuesLL 278 1 valuesLR)
private def valuesRLLLL : Tree := (.node (.node (.node (.node (.node .empty 1094 1 .empty) 1095 2 .empty) 1098 1 (.node (.node .empty 1100 2 .empty) 1101 3 .empty)) 1104 2 (.node (.node (.node .empty 1106 1 .empty) 1107 3 .empty) 1110 4 (.node .empty 1112 1 .empty))) 1113 2 (.node (.node (.node (.node .empty 1114 1 .empty) 1116 3 .empty) 1118 1 (.node .empty 1119 2 .empty)) 1120 3 (.node (.node (.node .empty 1305 0 .empty) 1308 1 .empty) 1310 1 (.node .empty 1311 2 .empty))))
private def valuesRLLLR : Tree := (.node (.node (.node (.node (.node .empty 1316 2 .empty) 1317 3 .empty) 1320 2 (.node (.node .empty 1322 1 .empty) 1323 3 .empty)) 1324 2 (.node (.node (.node .empty 1326 4 .empty) 1467 0 .empty) 1470 3 (.node .empty 1472 1 .empty))) 1473 2 (.node (.node (.node (.node .empty 1476 3 .empty) 1478 1 .empty) 1479 2 (.node .empty 1482 4 .empty)) 1484 2 (.node (.node (.node .empty 1485 1 .empty) 1486 2 .empty) 1488 3 (.node .empty 1490 1 .empty))))
private def valuesRLLL : Tree := (.node valuesRLLLL 1314 1 valuesRLLLR)
private def valuesRLLRL : Tree := (.node (.node (.node (.node (.node .empty 1492 3 .empty) 1737 0 .empty) 1740 1 (.node (.node .empty 1742 1 .empty) 1743 2 .empty)) 1746 1 (.node (.node (.node .empty 1748 2 .empty) 1749 3 .empty) 1752 2 (.node .empty 1754 1 .empty))) 1755 3 (.node (.node (.node (.node .empty 1758 4 .empty) 1760 1 .empty) 1761 2 (.node .empty 1764 3 .empty)) 1766 1 (.node (.node (.node .empty 1767 2 .empty) 1768 1 .empty) 1770 4 (.node .empty 1953 0 .empty))))
private def valuesRLLRR : Tree := (.node (.node (.node (.node (.node .empty 1958 1 .empty) 1959 2 .empty) 1962 1 (.node .empty 1964 2 .empty)) 1965 3 (.node (.node (.node .empty 1968 1 .empty) 1970 1 .empty) 1971 2 (.node .empty 1974 4 .empty))) 1976 1 (.node (.node (.node (.node .empty 1977 2 .empty) 1980 3 .empty) 1982 1 (.node .empty 1983 2 .empty)) 1984 3 (.node (.node (.node .empty 1986 3 .empty) 1988 2 .empty) 1989 0 (.node .empty 1990 1 .empty))))
private def valuesRLLR : Tree := (.node valuesRLLRL 1956 1 valuesRLLRR)
private def valuesRLL : Tree := (.node valuesRLLL 1491 2 valuesRLLR)
private def valuesRLRLL : Tree := (.node (.node (.node (.node (.node .empty 2226 3 .empty) 2228 2 .empty) 2229 1 (.node (.node .empty 2230 2 .empty) 2232 4 .empty)) 2234 1 (.node (.node (.node .empty 2235 2 .empty) 2238 3 .empty) 2240 1 (.node .empty 2637 0 .empty))) 2640 1 (.node (.node (.node (.node .empty 2642 1 .empty) 2643 2 .empty) 2646 4 (.node .empty 2648 1 .empty)) 2649 2 (.node (.node (.node .empty 2650 1 .empty) 2652 1 .empty) 2654 1 (.node .empty 2655 0 .empty))))
private def valuesRLRLR : Tree := (.node (.node (.node (.node (.node .empty 2964 1 .empty) 2966 1 .empty) 2967 2 (.node .empty 2970 3 .empty)) 2972 1 (.node (.node (.node .empty 2973 2 .empty) 2974 1 .empty) 2976 4 (.node .empty 2978 1 .empty))) 2979 0 (.node (.node (.node (.node .empty 2980 2 .empty) 2982 3 .empty) 2984 1 (.node .empty 2985 2 .empty)) 2986 1 (.node (.node (.node .empty 3969 0 .empty) 3972 1 .empty) 3974 1 (.node .empty 3975 2 .empty))))
private def valuesRLRL : Tree := (.node valuesRLRLL 2961 0 valuesRLRLR)
private def valuesRLRRL : Tree := (.node (.node (.node (.node (.node .empty 3978 1 .empty) 3980 2 .empty) 3981 3 (.node (.node .empty 3982 1 .empty) 4455 0 .empty)) 4458 3 (.node (.node (.node .empty 4460 1 .empty) 4461 2 .empty) 4462 1 (.node .empty 4464 1 .empty))) 4466 1 (.node (.node (.node (.node .empty 4467 2 .empty) 4468 3 .empty) 4470 3 (.node .empty 4473 0 .empty)) 4474 1 (.node (.node (.node .empty 4476 1 .empty) 4478 1 .empty) 4479 2 (.node .empty 4480 3 .empty))))
private def valuesRLRRR : Tree := (.node (.node (.node (.node (.node .empty 5304 2 .empty) 5306 1 .empty) 5307 3 (.node .empty 5308 2 .empty)) 5310 1 (.node (.node (.node .empty 5949 0 .empty) 5952 1 .empty) 5954 1 (.node .empty 5955 2 .empty))) 5958 1 (.node (.node (.node (.node .empty 5960 1 .empty) 5961 2 .empty) 5964 1 (.node .empty 5966 1 .empty)) 5967 2 (.node (.node (.node .empty 5968 3 .empty) 5970 3 .empty) 5972 2 (.node .empty 5973 1 .empty))))
private def valuesRLRR : Tree := (.node valuesRLRRL 5301 0 valuesRLRRR)
private def valuesRLR : Tree := (.node valuesRLRL 3976 1 valuesRLRR)
private def valuesRL : Tree := (.node valuesRLL 2223 0 valuesRLR)
private def valuesRRLLL : Tree := (.node (.node (.node (.node (.node .empty 7947 0 .empty) 7950 3 .empty) 7952 2 (.node (.node .empty 7953 1 .empty) 7956 2 .empty)) 7958 1 (.node (.node (.node .empty 7959 3 .empty) 7960 1 .empty) 7962 2 (.node .empty 7964 2 .empty))) 7965 1 (.node (.node (.node (.node .empty 7966 2 .empty) 8919 0 .empty) 8922 3 (.node .empty 8924 2 .empty)) 8925 1 (.node (.node (.node .empty 8928 2 .empty) 8930 1 .empty) 8931 3 (.node .empty 8934 4 .empty))))
private def valuesRRLLR : Tree := (.node (.node (.node (.node (.node .empty 8937 2 .empty) 8940 1 .empty) 8942 1 (.node (.node .empty 8943 2 .empty) 8946 1 .empty)) 8948 2 (.node (.node (.node .empty 8949 3 .empty) 8952 2 .empty) 8954 1 (.node .empty 8955 0 .empty))) 8956 2 (.node (.node (.node (.node .empty 8958 3 .empty) 8960 1 .empty) 8961 2 (.node .empty 8962 1 .empty)) 11925 0 (.node (.node (.node .empty 11928 2 .empty) 11930 1 .empty) 11931 3 (.node .empty 11934 4 .empty))))
private def valuesRRLL : Tree := (.node valuesRRLLL 8936 1 valuesRRLLR)
private def valuesRRLRL : Tree := (.node (.node (.node (.node (.node .empty 11937 2 .empty) 11938 1 .empty) 11940 1 (.node (.node .empty 11942 1 .empty) 11943 0 .empty)) 11944 1 (.node (.node (.node .empty 11946 2 .empty) 11948 1 .empty) 11949 3 (.node .empty 11950 1 .empty))) 15921 0 (.node (.node (.node (.node .empty 15924 1 .empty) 15926 1 .empty) 15927 2 (.node .empty 15928 1 .empty)) 15930 3 (.node (.node (.node .empty 17901 0 .empty) 17904 1 .empty) 17906 1 (.node .empty 17907 2 .empty))))
private def valuesRRLRR : Tree := (.node (.node (.node (.node (.node .empty 17910 1 .empty) 17912 1 .empty) 17913 2 (.node .empty 17914 1 .empty)) 17916 1 (.node (.node (.node .empty 17918 1 .empty) 17919 0 .empty) 17920 2 (.node .empty 17922 1 .empty))) 17924 2 (.node (.node (.node (.node .empty 17925 3 .empty) 23877 0 .empty) 23880 2 (.node .empty 23882 1 .empty)) 23883 3 (.node (.node (.node .empty 23886 1 .empty) 23888 2 .empty) 23889 3 (.node .empty 23890 1 .empty))))
private def valuesRRLR : Tree := (.node valuesRRLRL 17908 3 valuesRRLRR)
private def valuesRRL : Tree := (.node valuesRRLL 11936 1 valuesRRLR)
private def valuesRRRLL : Tree := (.node (.node (.node (.node (.node .empty 23894 1 .empty) 23895 0 .empty) 23896 2 (.node (.node .empty 23898 1 .empty) 23900 2 .empty)) 35811 0 (.node (.node (.node .empty 35814 3 .empty) 35816 1 .empty) 35817 2 (.node .empty 35820 3 .empty))) 35822 1 (.node (.node (.node (.node .empty 35823 2 .empty) 35826 3 .empty) 35828 2 (.node .empty 35829 1 .empty)) 35832 2 (.node (.node (.node .empty 35834 1 .empty) 35835 3 .empty) 35836 2 (.node .empty 35838 1 .empty))))
private def valuesRRRLR : Tree := (.node (.node (.node (.node (.node .empty 35841 2 .empty) 35842 1 .empty) 35844 3 (.node .empty 35846 1 .empty)) 35847 0 (.node (.node (.node .empty 35848 1 .empty) 35850 2 .empty) 47781 0 (.node .empty 47784 2 .empty))) 47786 1 (.node (.node (.node (.node .empty 47787 3 .empty) 47790 1 .empty) 47792 1 (.node .empty 47793 2 .empty)) 47794 1 (.node (.node (.node .empty 47795 0 .empty) 47796 3 .empty) 47797 0 (.node .empty 47798 1 .empty))))
private def valuesRRRL : Tree := (.node valuesRRRLL 35840 1 valuesRRRLR)
private def valuesRRRRL : Tree := (.node (.node (.node (.node (.node .empty 47800 1 .empty) 47801 0 .empty) 71667 0 (.node (.node .empty 71670 2 .empty) 71672 1 .empty)) 71673 3 (.node (.node (.node .empty 71676 2 .empty) 71678 1 .empty) 71679 3 (.node .empty 71682 4 .empty))) 71684 2 (.node (.node (.node (.node .empty 71685 1 .empty) 71688 4 .empty) 71690 1 (.node .empty 71691 2 .empty)) 71692 3 (.node (.node (.node .empty 71693 0 .empty) 71694 3 .empty) 71695 0 (.node .empty 71696 2 .empty))))
private def valuesRRRRR : Tree := (.node (.node (.node (.node (.node .empty 71698 2 .empty) 71699 0 .empty) 71700 3 (.node .empty 71701 0 .empty)) 71702 1 (.node (.node (.node .empty 143379 0 .empty) 143382 3 .empty) 143384 1 (.node .empty 143385 2 .empty))) 143388 1 (.node (.node (.node (.node .empty 143390 1 .empty) 143391 2 .empty) 143394 3 (.node .empty 143396 1 .empty)) 143397 2 (.node (.node (.node .empty 143400 4 .empty) 143402 1 .empty) 143403 2 (.node .empty 143404 3 .empty))))
private def valuesRRRR : Tree := (.node valuesRRRRL 71697 1 valuesRRRRR)
private def valuesRRR : Tree := (.node valuesRRRL 47799 0 valuesRRRR)
private def valuesRR : Tree := (.node valuesRRL 23892 1 valuesRRR)
private def valuesR : Tree := (.node valuesRL 5974 2 valuesRR)
private def values : Tree := (.node valuesL 1092 1 valuesR)

set_option maxHeartbeats 0 in
private theorem valuesLLLLL_ok : every (check (findValue values)) valuesLLLLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLLLR_ok : every (check (findValue values)) valuesLLLLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLLL_ok : every (check (findValue values)) valuesLLLL := by
  simp only [every, Bool.and_eq_true, valuesLLLL]
  exact ⟨⟨by decide, valuesLLLLL_ok⟩, valuesLLLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLLLRL_ok : every (check (findValue values)) valuesLLLRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLLRR_ok : every (check (findValue values)) valuesLLLRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLLR_ok : every (check (findValue values)) valuesLLLR := by
  simp only [every, Bool.and_eq_true, valuesLLLR]
  exact ⟨⟨by decide, valuesLLLRL_ok⟩, valuesLLLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLLL_ok : every (check (findValue values)) valuesLLL := by
  simp only [every, Bool.and_eq_true, valuesLLL]
  exact ⟨⟨by decide, valuesLLLL_ok⟩, valuesLLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLLRLL_ok : every (check (findValue values)) valuesLLRLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLRLR_ok : every (check (findValue values)) valuesLLRLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLRL_ok : every (check (findValue values)) valuesLLRL := by
  simp only [every, Bool.and_eq_true, valuesLLRL]
  exact ⟨⟨by decide, valuesLLRLL_ok⟩, valuesLLRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLLRRL_ok : every (check (findValue values)) valuesLLRRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLRRR_ok : every (check (findValue values)) valuesLLRRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLLRR_ok : every (check (findValue values)) valuesLLRR := by
  simp only [every, Bool.and_eq_true, valuesLLRR]
  exact ⟨⟨by decide, valuesLLRRL_ok⟩, valuesLLRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLLR_ok : every (check (findValue values)) valuesLLR := by
  simp only [every, Bool.and_eq_true, valuesLLR]
  exact ⟨⟨by decide, valuesLLRL_ok⟩, valuesLLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLL_ok : every (check (findValue values)) valuesLL := by
  simp only [every, Bool.and_eq_true, valuesLL]
  exact ⟨⟨by decide, valuesLLL_ok⟩, valuesLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLRLLL_ok : every (check (findValue values)) valuesLRLLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRLLR_ok : every (check (findValue values)) valuesLRLLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRLL_ok : every (check (findValue values)) valuesLRLL := by
  simp only [every, Bool.and_eq_true, valuesLRLL]
  exact ⟨⟨by decide, valuesLRLLL_ok⟩, valuesLRLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLRLRL_ok : every (check (findValue values)) valuesLRLRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRLRR_ok : every (check (findValue values)) valuesLRLRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRLR_ok : every (check (findValue values)) valuesLRLR := by
  simp only [every, Bool.and_eq_true, valuesLRLR]
  exact ⟨⟨by decide, valuesLRLRL_ok⟩, valuesLRLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLRL_ok : every (check (findValue values)) valuesLRL := by
  simp only [every, Bool.and_eq_true, valuesLRL]
  exact ⟨⟨by decide, valuesLRLL_ok⟩, valuesLRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLRRLL_ok : every (check (findValue values)) valuesLRRLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRRLR_ok : every (check (findValue values)) valuesLRRLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRRL_ok : every (check (findValue values)) valuesLRRL := by
  simp only [every, Bool.and_eq_true, valuesLRRL]
  exact ⟨⟨by decide, valuesLRRLL_ok⟩, valuesLRRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLRRRL_ok : every (check (findValue values)) valuesLRRRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRRRR_ok : every (check (findValue values)) valuesLRRRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesLRRR_ok : every (check (findValue values)) valuesLRRR := by
  simp only [every, Bool.and_eq_true, valuesLRRR]
  exact ⟨⟨by decide, valuesLRRRL_ok⟩, valuesLRRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLRR_ok : every (check (findValue values)) valuesLRR := by
  simp only [every, Bool.and_eq_true, valuesLRR]
  exact ⟨⟨by decide, valuesLRRL_ok⟩, valuesLRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesLR_ok : every (check (findValue values)) valuesLR := by
  simp only [every, Bool.and_eq_true, valuesLR]
  exact ⟨⟨by decide, valuesLRL_ok⟩, valuesLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesL_ok : every (check (findValue values)) valuesL := by
  simp only [every, Bool.and_eq_true, valuesL]
  exact ⟨⟨by decide, valuesLL_ok⟩, valuesLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRLLLL_ok : every (check (findValue values)) valuesRLLLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLLLR_ok : every (check (findValue values)) valuesRLLLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLLL_ok : every (check (findValue values)) valuesRLLL := by
  simp only [every, Bool.and_eq_true, valuesRLLL]
  exact ⟨⟨by decide, valuesRLLLL_ok⟩, valuesRLLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRLLRL_ok : every (check (findValue values)) valuesRLLRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLLRR_ok : every (check (findValue values)) valuesRLLRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLLR_ok : every (check (findValue values)) valuesRLLR := by
  simp only [every, Bool.and_eq_true, valuesRLLR]
  exact ⟨⟨by decide, valuesRLLRL_ok⟩, valuesRLLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRLL_ok : every (check (findValue values)) valuesRLL := by
  simp only [every, Bool.and_eq_true, valuesRLL]
  exact ⟨⟨by decide, valuesRLLL_ok⟩, valuesRLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRLRLL_ok : every (check (findValue values)) valuesRLRLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLRLR_ok : every (check (findValue values)) valuesRLRLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLRL_ok : every (check (findValue values)) valuesRLRL := by
  simp only [every, Bool.and_eq_true, valuesRLRL]
  exact ⟨⟨by decide, valuesRLRLL_ok⟩, valuesRLRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRLRRL_ok : every (check (findValue values)) valuesRLRRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLRRR_ok : every (check (findValue values)) valuesRLRRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRLRR_ok : every (check (findValue values)) valuesRLRR := by
  simp only [every, Bool.and_eq_true, valuesRLRR]
  exact ⟨⟨by decide, valuesRLRRL_ok⟩, valuesRLRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRLR_ok : every (check (findValue values)) valuesRLR := by
  simp only [every, Bool.and_eq_true, valuesRLR]
  exact ⟨⟨by decide, valuesRLRL_ok⟩, valuesRLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRL_ok : every (check (findValue values)) valuesRL := by
  simp only [every, Bool.and_eq_true, valuesRL]
  exact ⟨⟨by decide, valuesRLL_ok⟩, valuesRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRRLLL_ok : every (check (findValue values)) valuesRRLLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRLLR_ok : every (check (findValue values)) valuesRRLLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRLL_ok : every (check (findValue values)) valuesRRLL := by
  simp only [every, Bool.and_eq_true, valuesRRLL]
  exact ⟨⟨by decide, valuesRRLLL_ok⟩, valuesRRLLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRRLRL_ok : every (check (findValue values)) valuesRRLRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRLRR_ok : every (check (findValue values)) valuesRRLRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRLR_ok : every (check (findValue values)) valuesRRLR := by
  simp only [every, Bool.and_eq_true, valuesRRLR]
  exact ⟨⟨by decide, valuesRRLRL_ok⟩, valuesRRLRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRRL_ok : every (check (findValue values)) valuesRRL := by
  simp only [every, Bool.and_eq_true, valuesRRL]
  exact ⟨⟨by decide, valuesRRLL_ok⟩, valuesRRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRRRLL_ok : every (check (findValue values)) valuesRRRLL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRRLR_ok : every (check (findValue values)) valuesRRRLR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRRL_ok : every (check (findValue values)) valuesRRRL := by
  simp only [every, Bool.and_eq_true, valuesRRRL]
  exact ⟨⟨by decide, valuesRRRLL_ok⟩, valuesRRRLR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRRRRL_ok : every (check (findValue values)) valuesRRRRL := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRRRR_ok : every (check (findValue values)) valuesRRRRR := by decide

set_option maxHeartbeats 0 in
private theorem valuesRRRR_ok : every (check (findValue values)) valuesRRRR := by
  simp only [every, Bool.and_eq_true, valuesRRRR]
  exact ⟨⟨by decide, valuesRRRRL_ok⟩, valuesRRRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRRR_ok : every (check (findValue values)) valuesRRR := by
  simp only [every, Bool.and_eq_true, valuesRRR]
  exact ⟨⟨by decide, valuesRRRL_ok⟩, valuesRRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesRR_ok : every (check (findValue values)) valuesRR := by
  simp only [every, Bool.and_eq_true, valuesRR]
  exact ⟨⟨by decide, valuesRRL_ok⟩, valuesRRR_ok⟩

set_option maxHeartbeats 0 in
private theorem valuesR_ok : every (check (findValue values)) valuesR := by
  simp only [every, Bool.and_eq_true, valuesR]
  exact ⟨⟨by decide, valuesRL_ok⟩, valuesRR_ok⟩

set_option maxHeartbeats 0 in
private theorem values_ok : every (check (findValue values)) values := by
  simp only [every, Bool.and_eq_true, values]
  exact ⟨⟨by decide, valuesL_ok⟩, valuesR_ok⟩

private theorem certified (n v : Nat) (hv : findValue values n = some v) : G n = v :=
  certified_table values values_ok n v hv

set_option maxRecDepth 9000 in
/-- At offset 22 this legal seed at heap 143382 has value 2, while the
true value is 3. Consequently no uniform bound below 23 can hold. -/
theorem failure_at_22 : guess 23897 2 2 22 = 2 ∧ G 143404 = 3 := by
  have h0 := guess_zero 23897 2 2
  have h1 := guess_one 23897 2 2
  have h2 := guess_two 23897 2 2
  have h3 : guess 23897 2 2 3 = 1 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 2) (guess 23897 2 2 0) 5 (G 47795) = 1
    rw [h2, h0, certified 47795 0 (by decide)]
    decide
  have h4 : guess 23897 2 2 4 = 2 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 3) (guess 23897 2 2 1) (G 71693) 5 = 2
    rw [h3, h1, certified 71693 0 (by decide)]
    decide
  have h5 : guess 23897 2 2 5 = 0 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 4) (guess 23897 2 2 2) 5 5 = 0
    rw [h4, h2]
    decide
  have h6 : guess 23897 2 2 6 = 2 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 5) (guess 23897 2 2 3) (G 71694) (G 47796) = 2
    rw [h5, h3, certified 71694 3 (by decide), certified 47796 3 (by decide)]
    decide
  have h7 : guess 23897 2 2 7 = 0 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 6) (guess 23897 2 2 4) 5 5 = 0
    rw [h6, h4]
    decide
  have h8 : guess 23897 2 2 8 = 1 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 7) (guess 23897 2 2 5) (G 71695) 5 = 1
    rw [h7, h5, certified 71695 0 (by decide)]
    decide
  have h9 : guess 23897 2 2 9 = 3 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 8) (guess 23897 2 2 6) 5 (G 47797) = 3
    rw [h8, h6, certified 47797 0 (by decide)]
    decide
  have h10 : guess 23897 2 2 10 = 1 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 9) (guess 23897 2 2 7) (G 71696) 5 = 1
    rw [h9, h7, certified 71696 2 (by decide)]
    decide
  have h11 : guess 23897 2 2 11 = 0 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 10) (guess 23897 2 2 8) 5 5 = 0
    rw [h10, h8]
    decide
  have h12 : guess 23897 2 2 12 = 2 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 11) (guess 23897 2 2 9) (G 71697) (G 47798) = 2
    rw [h11, h9, certified 71697 1 (by decide), certified 47798 1 (by decide)]
    decide
  have h13 : guess 23897 2 2 13 = 0 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 12) (guess 23897 2 2 10) 5 5 = 0
    rw [h12, h10]
    decide
  have h14 : guess 23897 2 2 14 = 1 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 13) (guess 23897 2 2 11) (G 71698) 5 = 1
    rw [h13, h11, certified 71698 2 (by decide)]
    decide
  have h15 : guess 23897 2 2 15 = 3 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 14) (guess 23897 2 2 12) 5 (G 47799) = 3
    rw [h14, h12, certified 47799 0 (by decide)]
    decide
  have h16 : guess 23897 2 2 16 = 1 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 15) (guess 23897 2 2 13) (G 71699) 5 = 1
    rw [h15, h13, certified 71699 0 (by decide)]
    decide
  have h17 : guess 23897 2 2 17 = 0 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 16) (guess 23897 2 2 14) 5 5 = 0
    rw [h16, h14]
    decide
  have h18 : guess 23897 2 2 18 = 2 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 17) (guess 23897 2 2 15) (G 71700) (G 47800) = 2
    rw [h17, h15, certified 71700 3 (by decide), certified 47800 1 (by decide)]
    decide
  have h19 : guess 23897 2 2 19 = 0 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 18) (guess 23897 2 2 16) 5 5 = 0
    rw [h18, h16]
    decide
  have h20 : guess 23897 2 2 20 = 1 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 19) (guess 23897 2 2 17) (G 71701) 5 = 1
    rw [h19, h17, certified 71701 0 (by decide)]
    decide
  have h21 : guess 23897 2 2 21 = 3 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 20) (guess 23897 2 2 18) 5 (G 47801) = 3
    rw [h20, h18, certified 47801 0 (by decide)]
    decide
  have h22 : guess 23897 2 2 22 = 2 := by
    rw [guess_rec _ _ _ _ (by decide)]
    change mex4 (guess 23897 2 2 21) (guess 23897 2 2 19) (G 71702) 5 = 2
    rw [h21, h19, certified 71702 1 (by decide)]
    decide
  exact ⟨h22, certified 143404 3 (by decide)⟩

end IMark.Witness
