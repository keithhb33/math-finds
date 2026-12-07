import MathClaims.Midpoint

/-!
# Lower bounds for midpoint distance

Cycle vertices sit at even positions on a circle of circumference `2*n`.
A core edge moves two positions, and an edge incident to a cap moves one.
The shorter-arc triangle inequality then bounds the drop in the rounded
distance. The extra unit for two distinct caps is accounted for by the
even arc length between their odd positions.
-/

namespace MathClaims.RisingSun

theorem midpoint_zero_iff {n : Nat} (hn : 3 ≤ n) (u w : Vertex n) :
    midpointDistance n u.val w.val = 0 ↔ u = w := by
  have hu := u.isLt
  have hw := w.isLt
  rw [Fin.ext_iff]
  unfold midpointDistance midpointPos arcGap
  dsimp only
  split <;> split <;> split <;> omega


private theorem arcGap_triangle {m p q t : Nat} (hp : p < m) (hq : q < m) (ht : t < m) :
    arcGap m p t ≤ arcGap m p q + arcGap m q t := by
  simp only [arcGap]
  omega

private theorem midpoint_lt_circumference {n : Nat} (u : Vertex n) :
    midpointPos n u.val < 2 * n := by
  have := u.isLt
  unfold midpointPos
  split <;> omega

private theorem edge_midpoint_gap {n : Nat} (u v : Vertex n)
    (h : edge n u v = true) :
    arcGap (2 * n) (midpointPos n u.val) (midpointPos n v.val) ≤
      (if n ≤ u.val then 1 else 2) := by
  have hu := u.isLt
  have hv := v.isLt
  simp only [edge] at h
  split at h <;> simp only [decide_eq_true_eq] at h <;>
    simp only [midpointPos, arcGap] <;>
    (repeat' split) <;> omega

private theorem cap_gap_even {n i j : Nat} (hi : n ≤ i) (hj : n ≤ j) :
    arcGap (2 * n) (midpointPos n i) (midpointPos n j) % 2 = 0 := by
  simp only [midpointPos, if_neg (Nat.not_lt.mpr hi), if_neg (Nat.not_lt.mpr hj), arcGap]
  omega

theorem midpoint_lipschitz {n : Nat} (_hn : 3 ≤ n) (u v w : Vertex n)
    (h : edge n u v = true) :
    midpointDistance n u.val w.val ≤ midpointDistance n v.val w.val + 1 := by
  have ht := arcGap_triangle (midpoint_lt_circumference u)
    (midpoint_lt_circumference v) (midpoint_lt_circumference w)
  have he := edge_midpoint_gap u v h
  split at he <;> unfold midpointDistance <;> split <;> rename_i hfee
  all_goals first
    | have heven := cap_gap_even hfee.1 hfee.2.1
      split <;> omega
    | split <;> omega

end MathClaims.RisingSun
