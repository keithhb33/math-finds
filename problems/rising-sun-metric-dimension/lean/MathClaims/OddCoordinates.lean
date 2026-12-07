import MathClaims.Midpoint

/-! # Resolving coordinates for odd cycle lengths

For `n = 2k + 1`, take the cycle vertex with index zero and the cap on the
edge from `k−1` to `k`. We simplify the two distances separately on the
cycle vertices and caps. The resulting ordered pair determines the index.
-/

namespace MathClaims.RisingSun

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

/-- Distance to the cycle landmark, separated into its two arcs. -/
private def coord₁ (k i : Nat) :=
  let n := 2 * k + 1
  if i < n then
    if i ≤ k then i else n - i
  else
    let j := i - n
    if j ≤ k then j + 1 else n - j

/-- Distance to the cap landmark, with a separate zero at the cap itself. -/
private def coord₂ (k i : Nat) :=
  let n := 2 * k + 1
  if i < n then
    if i < k then k - i else i - k + 1
  else
    let j := i - n
    if j + 1 = k then 0 else if j < k then k - j else j - k + 2

private theorem odd_coord₁ (k i : Nat) (hk : 1 ≤ k) :
    midpointDistance (2 * k + 1) i 0 = coord₁ k i := by
  simp only [midpointDistance, arcGap, midpointPos, coord₁, Nat.min_def, Nat.max_def]
  repeat' first | omega | split

private theorem odd_coord₂ (k i : Nat) (hk : 1 ≤ k) (hi : i < (2 * k + 1) + (2 * k + 1 - 1)) :
    midpointDistance (2 * k + 1) i ((2 * k + 1) + (k - 1)) = coord₂ k i := by
  simp only [midpointDistance, arcGap, midpointPos, coord₂, Nat.min_def, Nat.max_def]
  repeat' first | omega | split

private theorem injective (k i j : Nat) (hk : 1 ≤ k)
    (hi : i < (2 * k + 1) + (2 * k + 1 - 1)) (hj : j < (2 * k + 1) + (2 * k + 1 - 1))
    (h₁ : coord₁ k i = coord₁ k j) (h₂ : coord₂ k i = coord₂ k j) : i = j := by
  simp only [coord₁, coord₂] at h₁ h₂
  repeat' first | omega | split at h₁ | split at h₂

/-- In an odd rising sun the distances to cycle vertex zero and cap k−1
distinguish every pair of vertices. -/
theorem odd_coordinates_injective (k : Nat) (hk : 1 ≤ k) (u v : Vertex (2 * k + 1))
    (h₁ : midpointDistance (2 * k + 1) u.val 0 = midpointDistance (2 * k + 1) v.val 0)
    (h₂ : midpointDistance (2 * k + 1) u.val ((2 * k + 1) + (k - 1)) =
      midpointDistance (2 * k + 1) v.val ((2 * k + 1) + (k - 1))) : u = v := by
  apply Fin.ext
  apply injective k u.val v.val hk u.isLt v.isLt
  · simpa only [odd_coord₁ k _ hk] using h₁
  · simpa only [odd_coord₂ k _ hk u.isLt, odd_coord₂ k _ hk v.isLt] using h₂

end MathClaims.RisingSun
