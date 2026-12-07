import Std

/-!
# Remainders over positive divisors

For positive `y`, the divisors of `y` lie between 1 and `y`. The function
`sumUpTo` enumerates this interval without using a factorization algorithm.
-/

namespace DivisorSquares

/-- Sum the remainders `x % d` for the divisors `d` of `y` in `1 ≤ d ≤ k`. -/
def sumUpTo (x y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumUpTo x y k + (if k + 1 ∣ y then x % (k + 1) else 0)

/-- The complete divisor-remainder sum for a positive `y`. -/
def remainderSum (x y : Nat) : Nat := sumUpTo x y y

/-- A prime has exactly the positive divisors 1 and itself. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- The two square values used in the proof are 4 and 9. -/
def HasWitness (x : Nat) : Prop :=
  ∃ y : Nat, 0 < y ∧ y < x ∧ (remainderSum x y = 4 ∨ remainderSum x y = 9)

/-- The original square-witness condition, allowing any square at least four. -/
def HasSquare (x : Nat) : Prop :=
  ∃ y k : Nat, 0 < y ∧ y < x ∧ 2 ≤ k ∧ remainderSum x y = k ^ 2

private theorem partial_prime_sum_zero {p : Nat} (hp : IsPrime p) (x k : Nat)
    (hk : k < p) : sumUpTo x p k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumUpTo, ih (by omega), Nat.zero_add]
    split
    next hd =>
      rcases hp.2 _ hd with hone | hself
      · rw [hone, Nat.mod_one]
      · omega
    next => rfl

/-- The divisor 1 contributes zero; the divisor `p` contributes `x % p`. -/
theorem remainderSum_prime {p : Nat} (hp : IsPrime p) (x : Nat) :
    remainderSum x p = x % p := by
  have hpos := hp.1
  cases p with
  | zero => omega
  | succ k =>
    rw [remainderSum, sumUpTo, partial_prime_sum_zero hp x k (by omega)]
    simp

/-- Every prime divisor at least five of `x − 4` is a witness with sum four. -/
theorem prime_case {x p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hdiv : p ∣ x - 4) (hx : 13 < x) : HasWitness x := by
  have hle := Nat.le_of_dvd (show 0 < x - 4 by omega) hdiv
  refine ⟨p, by omega, by omega, Or.inl ?_⟩
  rw [remainderSum_prime hp]
  calc
    x % p = ((x - 4) + 4) % p := by congr 1; omega
    _ = 4 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)

end DivisorSquares
