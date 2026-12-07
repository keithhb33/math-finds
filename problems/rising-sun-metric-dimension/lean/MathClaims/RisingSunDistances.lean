import MathClaims.MidpointBounds
import MathClaims.MidpointStep
import MathClaims.Certificate

/-!
# Shortest-path distances in every rising sun graph

Starting from a vertex distinct from the target, move toward the target on
the shorter circular arc. A step out of a core vertex travels two midpoint
positions. A step out of a cap travels one. The first and last core vertices
are adjacent across the wraparound edge.
-/
namespace MathClaims.RisingSun
set_option maxHeartbeats 400000
local macro "circle_arith" : tactic =>
  `(tactic| (simp only [Nat.min_def, Nat.max_def] at *
             repeat' first | omega | split at *))

/-- Distance in the direction of increasing circular coordinates. -/
private def forward (m p q : Nat) : Nat :=
  if p ≤ q then q - p else m - p + q

/-- A step along the shorter forward arc decreases its length by the length of the step. -/
private theorem forward_step {n p q v s : Nat}
    (hp : p < 2*n) (hq : q < 2*n) (hv : v < 2*n)
    (hshort : forward (2*n) p q ≤ forward (2*n) q p)
    (hsize : s ≤ arcGap (2*n) p q)
    (hstep : p + s = v ∨ p + s = v + 2*n) :
    arcGap (2*n) p q = arcGap (2*n) v q + s := by
  unfold forward at hshort
  unfold arcGap at *
  dsimp only at *
  circle_arith

private theorem back_step {n p q v s : Nat}
    (hp : p < 2*n) (hq : q < 2*n) (hv : v < 2*n)
    (hshort : forward (2*n) q p ≤ forward (2*n) p q)
    (hsize : s ≤ arcGap (2*n) p q)
    (hstep : v + s = p ∨ v + s = p + 2*n) :
    arcGap (2*n) p q = arcGap (2*n) v q + s := by
  unfold forward at hshort
  unfold arcGap at *
  dsimp only at *
  circle_arith

private def stride (n i : Nat) : Nat := if i < n then 2 else 1
private def rightIndex (n i : Nat) : Nat :=
  if i < n then (if i + 1 < n then i + 1 else 0) else i - n + 1
private def leftIndex (n i : Nat) : Nat :=
  if i < n then (if i = 0 then n - 1 else i - 1) else i - n

private theorem midpoint_bound {n i : Nat} (hn : 3 ≤ n) (hi : i < n+(n-1)) :
    midpointPos n i < 2*n := by
  unfold midpointPos
  split <;> omega

private theorem right_core {n i : Nat} (hn : 3 ≤ n) (hi : i < n+(n-1)) :
    rightIndex n i < n := by
  unfold rightIndex
  split <;> (try split) <;> omega

private theorem left_core {n i : Nat} (hn : 3 ≤ n) (hi : i < n+(n-1)) :
    leftIndex n i < n := by
  unfold leftIndex
  split <;> (try split) <;> omega

private def rightVertex {n : Nat} (hn : 3 ≤ n) (u : Vertex n) : Vertex n :=
  ⟨rightIndex n u.val, by have := right_core hn u.isLt; omega⟩

private def leftVertex {n : Nat} (hn : 3 ≤ n) (u : Vertex n) : Vertex n :=
  ⟨leftIndex n u.val, by have := left_core hn u.isLt; omega⟩

private theorem right_edge {n : Nat} (hn : 3 ≤ n) (u : Vertex n) :
    edge n u (rightVertex hn u) = true := by
  have hu := u.isLt
  simp only [edge, rightVertex, rightIndex, Nat.min_def, Nat.max_def]
  repeat' split
  all_goals simp [decide_eq_true_eq] <;> try omega

private theorem left_edge {n : Nat} (hn : 3 ≤ n) (u : Vertex n) :
    edge n u (leftVertex hn u) = true := by
  have hu := u.isLt
  simp only [edge, leftVertex, leftIndex, Nat.min_def, Nat.max_def]
  repeat' split
  all_goals simp [decide_eq_true_eq] <;> try omega

private theorem right_pos {n : Nat} (hn : 3 ≤ n) (u : Vertex n) :
    midpointPos n u.val + stride n u.val = midpointPos n (rightVertex hn u).val ∨
    midpointPos n u.val + stride n u.val = midpointPos n (rightVertex hn u).val + 2*n := by
  have hu := u.isLt
  simp only [rightVertex, midpointPos, if_pos (right_core hn hu), rightIndex, stride]
  repeat' first | omega | split

private theorem left_pos {n : Nat} (hn : 3 ≤ n) (u : Vertex n) :
    midpointPos n (leftVertex hn u).val + stride n u.val = midpointPos n u.val ∨
    midpointPos n (leftVertex hn u).val + stride n u.val = midpointPos n u.val + 2*n := by
  have hu := u.isLt
  simp only [leftVertex, midpointPos, if_pos (left_core hn hu), leftIndex, stride]
  repeat' first | omega | split

private theorem close_is_neighbor {n : Nat} (u w : Vertex n)
    (hd : midpointPos n u.val + 1 = midpointPos n w.val ∨
      midpointPos n w.val + 1 = midpointPos n u.val) : edge n u w = true := by
  have hu := u.isLt
  have hw := w.isLt
  simp only [edge, Nat.min_def, Nat.max_def]
  unfold midpointPos at hd
  repeat' first | split at hd | split
  all_goals simp [decide_eq_true_eq] <;> omega

/-- At non-neighbors the shorter arc has room for a whole step toward the landmark. -/
private theorem nonedge_gap {n : Nat} (hn : 3 ≤ n) (u w : Vertex n)
    (hne : u ≠ w) (h : edge n u w ≠ true) :
    stride n u.val ≤ arcGap (2*n) (midpointPos n u.val) (midpointPos n w.val) := by
  have hu := u.isLt
  have hw := w.isLt
  have hi : u.val ≠ w.val := fun h => hne (Fin.ext h)
  have neq : midpointPos n u.val ≠ midpointPos n w.val := by
    unfold midpointPos
    split <;> split <;> omega
  have bound (i : Vertex n) : midpointPos n i.val ≤ 2*n-2 := by
    have := i.isLt
    unfold midpointPos
    split <;> omega
  have hu' := bound u
  have hw' := bound w
  have hr : midpointPos n u.val + 1 ≠ midpointPos n w.val :=
    fun e => h (close_is_neighbor u w (Or.inl e))
  have hl : midpointPos n w.val + 1 ≠ midpointPos n u.val :=
    fun e => h (close_is_neighbor u w (Or.inr e))
  have htwo : 2 ≤ arcGap (2*n) (midpointPos n u.val) (midpointPos n w.val) := by
    unfold arcGap
    dsimp only
    simp only [Nat.min_def, Nat.max_def]
    repeat' first | omega | split
  unfold stride
  split <;> omega

theorem midpointDistance_correct {n : Nat} (hn : 3 ≤ n) (u w : Vertex n) :
    IsDistance n u w (midpointDistance n u.val w.val) := by
  apply distance_of_potential w (fun x => midpointDistance n x.val w.val)
    (fun x => midpoint_zero_iff hn x w) (fun x y => midpoint_lipschitz hn x y w)
  intro x hne
  by_cases adjacent : edge n x w = true
  · refine ⟨w, adjacent, ?_⟩
    have hw := (midpoint_zero_iff hn w w).2 rfl
    have hx : midpointDistance n x.val w.val ≠ 0 :=
      fun hz => hne ((midpoint_zero_iff hn x w).1 hz)
    have hle := midpoint_lipschitz hn x w w adjacent
    omega
  · have gap := nonedge_gap hn x w hne adjacent
    have hx := midpoint_bound hn x.isLt
    have hw := midpoint_bound hn w.isLt
    have ix : x.val ≠ w.val := fun heq => hne (Fin.ext heq)
    let p := midpointPos n x.val
    let q := midpointPos n w.val
    by_cases hdir : forward (2*n) p q ≤ forward (2*n) q p
    · let v := rightVertex hn x
      have step := forward_step hx hw (midpoint_bound hn v.isLt) hdir gap (right_pos hn x)
      exact ⟨v, right_edge hn x, midpoint_step_reduces hn x.isLt w.isLt
        (right_core hn x.isLt) ix step⟩
    · let v := leftVertex hn x
      have step := back_step hx hw (midpoint_bound hn v.isLt) (Nat.le_of_not_ge hdir) gap
        (left_pos hn x)
      exact ⟨v, left_edge hn x, midpoint_step_reduces hn x.isLt w.isLt
        (left_core hn x.isLt) ix step⟩

end MathClaims.RisingSun
