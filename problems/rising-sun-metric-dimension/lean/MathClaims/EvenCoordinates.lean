import MathClaims.Midpoint
/-!
# Even cycles

For a cycle of length `2*k`, use the caps on the edges `(0,1)` and `(k−1,k)`.
The eight rows below distinguish the two boundary cycle vertices, the two
landmarks, and the cycle vertices and caps on the two arcs between them.
-/
namespace MathClaims.RisingSun

/-- Ordered distances to the two chosen caps, by vertex index. -/
private def evenProfile (k i : Nat) : Nat × Nat :=
  if i = 0 then (1, k)
  else if i < k then (i, k - i)
  else if i = k then (k, 1)
  else if i < 2*k then (2*k + 1 - i, i + 1 - k)
  else if i = 2*k then (0, k)
  else if i < 3*k - 1 then (i + 1 - 2*k, 3*k - i)
  else if i = 3*k - 1 then (k, 0)
  else (4*k + 1 - i, i + 2 - 3*k)

set_option maxHeartbeats 3500000 in
private theorem evenProfile_correct (k i : Nat) (hk : 2 ≤ k) (hi : i < 4*k - 1) :
    evenProfile k i =
      (midpointDistance (2*k) i (2*k), midpointDistance (2*k) i (3*k-1)) := by
  unfold evenProfile
  repeat' split
  all_goals apply Prod.ext
  all_goals simp [midpointDistance, midpointPos, arcGap, Nat.min_def, Nat.max_def, *]
  all_goals repeat' (first | (split <;> try omega) | (split at * <;> try omega))
  all_goals omega

set_option maxHeartbeats 1800000 in
private theorem evenProfile_injective (k i j : Nat) (hk : 2 ≤ k)
    (h : evenProfile k i = evenProfile k j) : i = j := by
  unfold evenProfile at h
  repeat' split at h
  all_goals simp only [Prod.mk.injEq] at h
  all_goals omega

/-- Equality of both landmark distances identifies the vertex. -/
theorem even_coordinates_injective (k : Nat) (hk : 2 ≤ k) (u v : Vertex (2*k))
    (h₁ : midpointDistance (2*k) u.val (2*k) = midpointDistance (2*k) v.val (2*k))
    (h₂ : midpointDistance (2*k) u.val (3*k-1) = midpointDistance (2*k) v.val (3*k-1)) : u = v := by
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  apply evenProfile_injective k _ _ hk
  rw [evenProfile_correct k u.val hk (by omega), evenProfile_correct k v.val hk (by omega), h₁, h₂]

end MathClaims.RisingSun
