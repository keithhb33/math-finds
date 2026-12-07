import Std

/-!
# The odd rising-sun claim

Ali, Rahim and Ali, *On three families of graphs with constant metric dimension*,
JCMCC 91 (2014), pp. 115–121. The graph is defined on p. 116; Theorem 2
claims metric dimension three for all odd cycle lengths at least three.

Vertices are zero-indexed. The first n vertices form the cycle. The next n−1
vertices are the caps attached to consecutive cycle vertices. The wraparound
edge has no cap. Only n ≥ 3 is used in the claim.
-/

namespace MathClaims.RisingSun

abbrev Vertex (n : Nat) := Fin (n + (n - 1))

/-- Edges between distinct cycle vertices are exactly the consecutive pairs
and the wraparound pair. A cap with index n+i meets vertices i and i+1. -/
def edge (n : Nat) (u v : Vertex n) : Bool :=
  let i := min u.val v.val
  let j := max u.val v.val
  if j < n then
    decide (i + 1 = j ∨ (i = 0 ∧ j + 1 = n ∧ i ≠ j))
  else
    decide (i < n ∧ (i = j - n ∨ i = (j - n) + 1))

/-- Existence of an edge-by-edge walk of exactly the specified length. -/
def Walk (n : Nat) : Nat → Vertex n → Vertex n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, edge n u w = true ∧ Walk n k w v

/-- The unweighted shortest-path distance is exactly d. -/
def IsDistance (n : Nat) (u v : Vertex n) (d : Nat) : Prop :=
  Walk n d u v ∧ ∀ k, k < d → ¬ Walk n k u v

/-- The shortest walk length between fixed endpoints is unique. -/
theorem distance_unique {n a b : Nat} {u v : Vertex n}
    (ha : IsDistance n u v a) (hb : IsDistance n u v b) : a = b := by
  have hab : ¬ b < a := fun h => ha.2 b h hb.1
  have hba : ¬ a < b := fun h => hb.2 a h ha.1
  omega

/-- A landmark distinguishes two vertices by their shortest-path distances. -/
def Separates (n : Nat) (w u v : Vertex n) : Prop :=
  ∃ a b, IsDistance n u w a ∧ IsDistance n v w b ∧ a ≠ b

def Resolves (n : Nat) (landmarks : List (Vertex n)) : Prop :=
  ∀ u v, u ≠ v → ∃ w ∈ landmarks, Separates n w u v

/-- A duplicate-free list represents a finite set. Dimension d means that
some resolving set has d landmarks and every resolving set has at least d. -/
def HasMetricDimension (n d : Nat) : Prop :=
  (∃ landmarks : List (Vertex n),
    landmarks.Nodup ∧ landmarks.length = d ∧ Resolves n landmarks) ∧
  ∀ landmarks : List (Vertex n),
    landmarks.Nodup → Resolves n landmarks → d ≤ landmarks.length

private theorem walk_one_iff (n : Nat) (u v : Vertex n) :
    Walk n 1 u v ↔ edge n u v = true := by
  change (∃ w, edge n u w = true ∧ w = v) ↔ _
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h
  · intro h
    exact ⟨v, h, rfl⟩

/-- Candidate distance on the five-vertex instance. Its correctness in both
directions is proved below, using graph walks. -/
def distanceThree (u v : Vertex 3) : Nat :=
  if u = v then 0 else if edge 3 u v then 1 else 2

private theorem nonneighbors_via_center :
    ∀ u v : Vertex 3, u ≠ v → edge 3 u v ≠ true →
      edge 3 u 1 = true ∧ edge 3 1 v = true := by decide

theorem distanceThree_correct (u v : Vertex 3) :
    IsDistance 3 u v (distanceThree u v) := by
  by_cases heq : u = v
  · subst v
    rw [show distanceThree u u = 0 by simp [distanceThree]]
    exact ⟨rfl, by intro k hk; omega⟩
  · by_cases he : edge 3 u v = true
    · simp only [distanceThree, if_neg heq, if_pos he]
      refine ⟨(walk_one_iff 3 u v).2 he, ?_⟩
      intro k hk hw
      have : k = 0 := by omega
      subst k
      exact heq hw
    · simp only [distanceThree, if_neg heq, if_neg he]
      obtain ⟨toCenter, fromCenter⟩ := nonneighbors_via_center u v heq he
      refine ⟨⟨1, toCenter, (walk_one_iff 3 1 v).2 fromCenter⟩, ?_⟩
      intro k hk hw
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · exact heq hw
      · exact he ((walk_one_iff 3 u v).1 hw)

private theorem separates_iff (w u v : Vertex 3) :
    Separates 3 w u v ↔ distanceThree u w ≠ distanceThree v w := by
  constructor
  · rintro ⟨a, b, ha, hb, hne⟩ heq
    exact hne ((distance_unique ha (distanceThree_correct u w)).trans
      (heq.trans (distance_unique hb (distanceThree_correct v w)).symm))
  · intro hne
    exact ⟨_, _, distanceThree_correct u w, distanceThree_correct v w, hne⟩

/-- The two named landmarks are the endpoints of the uncapped cycle edge.
The finite check uses the kernel's ordinary decidable equality. -/
private theorem landmark_coordinates_injective :
    ∀ u v : Vertex 3,
      distanceThree u 0 = distanceThree v 0 →
      distanceThree u 2 = distanceThree v 2 → u = v := by decide

theorem two_landmarks_resolve : Resolves 3 [0, 2] := by
  intro u v hne
  by_cases h₀ : distanceThree u 0 = distanceThree v 0
  · have h₂ : distanceThree u 2 ≠ distanceThree v 2 :=
      fun h => hne (landmark_coordinates_injective u v h₀ h)
    exact ⟨2, by decide, (separates_iff 2 u v).2 h₂⟩
  · exact ⟨0, by decide, (separates_iff 0 u v).2 h₀⟩

private theorem every_landmark_has_collision :
    ∀ w : Vertex 3, ∃ u v : Vertex 3,
      u ≠ v ∧ distanceThree u w = distanceThree v w := by
  have collisions : ∀ w : Vertex 3,
      distanceThree 0 w = distanceThree 1 w ∨
      distanceThree 0 w = distanceThree 2 w ∨
      distanceThree 1 w = distanceThree 2 w := by decide
  intro w
  rcases collisions w with h | h | h
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨0, 2, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩

private theorem singleton_fails (w : Vertex 3) : ¬ Resolves 3 [w] := by
  intro hres
  obtain ⟨u, v, hne, heq⟩ := every_landmark_has_collision w
  obtain ⟨z, hz, hs⟩ := hres u v hne
  have hzw : z = w := List.mem_singleton.mp hz
  subst z
  exact (separates_iff w u v).1 hs heq

private theorem resolving_list_lower_bound (ws : List (Vertex 3))
    (hres : Resolves 3 ws) : 2 ≤ ws.length := by
  cases ws with
  | nil =>
    obtain ⟨z, hz, _⟩ := hres 0 1 (by decide)
    cases hz
  | cons w rest =>
    cases rest with
    | nil => exact False.elim (singleton_fails w hres)
    | cons v more => simp only [List.length_cons]; omega

/-- The three-cycle rising sun has metric dimension exactly two. -/
theorem counterexample_dimension_two : HasMetricDimension 3 2 :=
  ⟨⟨[0, 2], by decide, rfl, two_landmarks_resolve⟩,
    fun ws _ hres => resolving_list_lower_bound ws hres⟩

/-- The odd branch of Theorem 2, including its published lower endpoint. -/
def PublishedOddClaim : Prop :=
  ∀ n : Nat, 3 ≤ n → n % 2 = 1 → HasMetricDimension n 3

/-- A single counterexample to the odd branch refutes the universal claim. -/
theorem published_odd_claim_is_false : ¬ PublishedOddClaim := by
  intro h
  have hmin := (h 3 (by decide) (by decide)).2 [0, 2] (by decide) two_landmarks_resolve
  exact (by decide : ¬ 3 ≤ ([0, 2] : List (Vertex 3)).length) hmin

end MathClaims.RisingSun
