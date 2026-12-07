import Std

/-!
A finite normalized generating function for partitions containing the staircase
`(d-1, d-2, ..., 0)`. The coordinate chosen in row i is the gap between
that row and the next. The last branch in a capped gap represents the whole
geometric tail. Over a ring the operation `mix z x y` is `(1-z)*x + z*y`.
The proof uses only its two displayed identities, so works over any scalar
system with these identities.
-/
namespace Durfee.Gaps

variable {R : Type} (mix : R → R → R → R) (one zero : R)

/-- Normalized geometric sum. At the cap the entire remaining mass is assigned
to one branch. -/
def gap (z : R) : Nat → (Nat → R) → R
  | 0, f => f 0
  | cap + 1, f => mix z (f 0) (gap z cap (fun g => f (g + 1)))

theorem gap_constant (idem : ∀ z x, mix z x x = x) (z x : R) (cap : Nat) :
    gap mix z cap (fun _ => x) = x := by
  induction cap with
  | zero => rfl
  | succ cap ih => simpa [gap, ih] using idem z x

theorem gap_at_one (atOne : ∀ x y, mix one x y = y) (cap : Nat) (f : Nat → R) :
    gap mix one cap f = f cap := by
  induction cap generalizing f with
  | zero => rfl
  | succ cap ih => simp [gap, atOne, ih]

/-- Starting below row i with accumulated height h, enforce the staircase
condition at row i and continue towards row 1. Here w(i) represents q^i. -/
def rows (w : Nat → R) (d cap : Nat) : Nat → Nat → R
  | 0, _ => one
  | i + 1, h => gap mix (w (i + 1)) cap (fun g =>
      if d ≤ h + g + (i + 1) then rows w d cap i (h + g) else zero)

theorem rows_above_staircase (idem : ∀ z x, mix z x x = x) (w : Nat → R)
    (d cap i h : Nat) (high : d ≤ h) : rows mix one zero w d cap i h = one := by
  induction i generalizing h with
  | zero => rfl
  | succ i ih =>
    unfold rows
    have branch : (fun g => if d ≤ h + g + (i + 1) then
        rows mix one zero w d cap i (h + g) else zero) = fun _ => one := by
      funext g
      rw [if_pos (by omega), ih (h + g) (by omega)]
    rw [branch, gap_constant mix idem]

/-- At a positive multiple p of the order of q, w(p)=1. The gap at p reaches
the cap. All p rows above the cut then satisfy the staircase condition. -/
theorem cut (idem : ∀ z x, mix z x x = x) (atOne : ∀ x y, mix one x y = y)
    (w : Nat → R) (p b cap h : Nat) (hcap : p + b ≤ cap)
    (hp : p = 0 ∨ w p = one) :
    rows mix one zero w (p+b) cap p h = one := by
  cases p with
  | zero => rfl
  | succ p =>
    have hw : w (p+1) = one := hp.resolve_left (by omega)
    rw [rows, hw, gap_at_one mix one atOne, if_pos (by omega)]
    exact rows_above_staircase mix one zero idem w _ _ _ _ (by omega)

/-- Periodic specialization of the normalized staircase numerator. For a
root of unity take p = m * (d / m), b = d % m and w(i) = q^i. The same cap
is used on both sides; any cap at least d gives the exact polynomial. -/
theorem reduce_rank (idem : ∀ z x, mix z x x = x)
    (atOne : ∀ x y, mix one x y = y) (w : Nat → R) (p b cap : Nat)
    (hcap : p+b ≤ cap) (hp : p = 0 ∨ w p = one)
    (shift : ∀ i, w (p+i) = w i) (j h : Nat) :
    rows mix one zero w (p+b) cap (p+j) h = rows mix one zero w b cap j h := by
  induction j generalizing h with
  | zero => simpa [rows] using cut mix one zero idem atOne w p b cap h hcap hp
  | succ j ih =>
    rw [Nat.add_succ, rows, rows]
    rw [Nat.add_assoc p j 1, shift]
    congr 1
    funext g
    by_cases ok : b ≤ h+g+(j+1)
    · rw [if_pos ok, if_pos (by omega), ih]
    · rw [if_neg ok, if_neg (by omega)]

/-- A single period for the row weights suffices for every rank. For
`w j = ζ^j`, periodicity follows from `ζ^m = 1`. -/
theorem periodic_numerator (idem : ∀ z x, mix z x x = x)
    (atOne : ∀ x y, mix one x y = y) (w : Nat → R) (m : Nat)
    (start : w 0 = one) (periodic : ∀ i, w (m+i) = w i) (a b cap : Nat)
    (hcap : m*a+b ≤ cap) :
    rows mix one zero w (m*a+b) cap (m*a+b) 0 =
      rows mix one zero w b cap b 0 := by
  have translate (i : Nat) : w (m*a+i) = w i := by
    clear hcap
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, Nat.add_comm (m*a) m, Nat.add_assoc, periodic]
      exact ih
  apply reduce_rank mix one zero idem atOne w (m*a) b cap hcap
  · right
    simpa using (translate 0).trans start
  · exact translate

end Durfee.Gaps
