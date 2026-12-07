import Game

/-! Exact anchored evaluation of i-Mark({1,3},{2,3}). -/
namespace IMark

/-- The values at three consecutive positions in the arithmetic progression of
starting positions used by the algorithm. -/
theorem anchor_triple (h : Nat) (hh : 1 ≤ h) :
    (G (54*h+9), G (54*h+10), G (54*h+11)) =
    (0, mex4 0 0 (G ((54*h+10)/2)) 5, 0) := by
  have e6 := bounds (54*h+6) (by omega)
  have e8 := bounds (54*h+8) (by omega)
  have d3 := bounds (18*h+3) (by omega)
  have z7 := bounds (54*h+7) (by omega)
  have z11 := bounds (54*h+11) (by omega)
  simp only [allowed] at e6 e8 d3 z7 z11
  have he6 : G (54*h+6) ≠ 0 := by split at e6 <;> repeat' (first | split at e6 | omega)
  have he8 : G (54*h+8) ≠ 0 := by split at e8 <;> repeat' (first | split at e8 | omega)
  have hd3 : G (18*h+3) ≠ 0 := by split at d3 <;> repeat' (first | split at d3 | omega)
  have h7 : G (54*h+7) = 0 := by split at z7 <;> omega
  have h11 : G (54*h+11) = 0 := by split at z11 <;> omega
  have h9 : G (54*h+9) = 0 := by
    rw [recurrence _ (by omega)]
    rw [show 54*h+9-1 = 54*h+8 by omega, show 54*h+9-3 = 54*h+6 by omega]
    rw [if_neg (by omega : ¬ (54*h+9)%2=0), if_pos (by omega : (54*h+9)%3=0)]
    rw [show (54*h+9)/3 = 18*h+3 by omega]
    simp [mex4, he8, he6, hd3]
  rw [h9, h11, recurrence (54*h+10) (by omega)]
  rw [show 54*h+10-1 = 54*h+9 by omega, show 54*h+10-3 = 54*h+7 by omega,
    h9, h7, if_pos (by omega : (54*h+10)%2=0), if_neg (by omega : ¬(54*h+10)%3=0)]

/-- Window beginning at r. Index t stores the triple at r+t through r+t+2. -/
def window (r : Nat) (query : Nat → Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, mex4 0 0 (query ((r+1)/2)) 5, 0)
  | t+1 =>
    let (a,b,c) := window r query t
    let x := r+t+3
    (b, c, mex4 c a (if x%2=0 then query (x/2) else 5)
      (if x%3=0 then query (x/3) else 5))

theorem window_correct (h N : Nat) (hh : 1 ≤ h) (query : Nat → Nat)
    (hq : ∀ i, i < N → query i = G i)
    (t : Nat) (ht : 54*h+9+t+2 ≤ N) :
    window (54*h+9) query t =
      (G (54*h+9+t), G (54*h+9+t+1), G (54*h+9+t+2)) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero, window]
    rw [hq _ (by omega)]
    exact (anchor_triple h hh).symm
  | succ t ih =>
    rw [window, ih (by omega)]
    let x := 54*h+9+t+3
    have hx : x ≤ N := by dsimp [x]; omega
    have hrec := recurrence x (by dsimp [x]; omega)
    have ha : x-1 = 54*h+9+t+2 := by dsimp [x]
    have hb : x-3 = 54*h+9+t := by dsimp [x]; omega
    rw [ha, hb] at hrec
    change (_, _, mex4 _ _ (if x%2=0 then query (x/2) else 5)
      (if x%3=0 then query (x/3) else 5)) = (_, _, G x)
    rw [hq (x/2) (by dsimp [x] at *; omega), hq (x/3) (by dsimp [x] at *; omega)]
    rw [hrec]
    simp only [Nat.add_assoc]

/-- A structurally recursive bounded-window evaluator. Each divided heap is
strictly smaller than its parent. Initial fuel n therefore suffices. -/
def anchoredWithFuel : Nat → Nat → Nat
  | 0, n => if n < 65 then G n else 0
  | fuel+1, n =>
    if n < 65 then G n else
      let r := 54*((n-11)/54)+9
      (window r (anchoredWithFuel fuel) (n-(r+2))).2.2

def anchored (n : Nat) : Nat := anchoredWithFuel n n

theorem anchoredWithFuel_correct (fuel n : Nat) (hf : n ≤ fuel) :
    anchoredWithFuel fuel n = G n := by
  induction fuel generalizing n with
  | zero =>
    have hs : n < 65 := by omega
    simp [anchoredWithFuel, hs]
  | succ fuel ih =>
    rw [anchoredWithFuel]
    split
    · rfl
    · rename_i large
      let h := (n-11)/54
      have hh : 1 ≤ h := by dsimp [h]; omega
      have hr : 54*h+9+2 ≤ n := by dsimp [h]; omega
      have hq (i : Nat) (hi : i < n) : anchoredWithFuel fuel i = G i := ih i (by omega)
      have hw := window_correct h n hh (anchoredWithFuel fuel) hq (n-(54*h+9+2)) (by omega)
      change (window (54*h+9) (anchoredWithFuel fuel) _).2.2 = G n
      rw [hw, show 54*h+9+(n-(54*h+9+2))+2=n by omega]

/-- Every result of the bounded-window evaluator agrees with normal play. -/
theorem anchored_correct (n : Nat) : anchored n = G n :=
  anchoredWithFuel_correct n n (Nat.le_refl _)

end IMark
