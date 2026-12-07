import Std

/-! The multivariate Durfee numerator, using integer substitutions for all but
its last variable. Coefficients are in ascending order, so `[a,b]` means `a+bz`.
The input list `previous` is `(x_{d-1}, …, x₁)` in reverse order. -/
namespace Durfee

/-- Horner evaluation at an integer. -/
def evaluate : List Int → Int → Int
  | [], _ => 0
  | a :: p, z => a + z * evaluate p z

/-- Scalar multiplication, dropping the whole coefficient list for scalar zero. -/
def scale (c : Int) (p : List Int) : List Int :=
  if c = 0 then [] else p.map (fun a => c * a)

private theorem evaluate_map (c z : Int) (p : List Int) :
    evaluate (p.map (fun a => c * a)) z = c * evaluate p z := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih => simp [evaluate, ih, Int.mul_add, Int.mul_left_comm]

private theorem evaluate_scale (c z : Int) (p : List Int) :
    evaluate (scale c p) z = c * evaluate p z := by
  by_cases hc : c = 0 <;> simp [scale, hc, evaluate, evaluate_map]

/-- If `p(z) = Σ aⱼzʲ`, this has value `Σ aⱼxʲ(1+z+⋯+zʲ)`. -/
def geometricLift (x : Int) : List Int → List Int
  | [] => []
  | a :: p => evaluate (a :: p) x :: scale x (geometricLift x p)

local macro "normalize_ints" : tactic => `(tactic|
  (simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
     Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at * <;> omega))

private theorem lift_identity (p : List Int) (x z : Int) :
    (1 - z) * evaluate (geometricLift x p) z = evaluate p x - z * evaluate p (x*z) := by
  induction p with
  | nil => simp [geometricLift, evaluate]
  | cons a p ih =>
    simp only [geometricLift, evaluate, evaluate_scale]
    have h := congrArg (fun t : Int => (z*x)*t) ih
    change (z*x)*((1-z)*evaluate (geometricLift x p) z) =
      (z*x)*(evaluate p x - z*evaluate p (x*z)) at h
    normalize_ints

/-- Division-free form of the numerator recurrence, `s` being x₁⋯x_d. -/
def next (p : List Int) (x s : Int) : List Int :=
  evaluate p x :: scale (1-s) (geometricLift x p)

def product : List Int → Int
  | [] => 1
  | x :: xs => x * product xs

/-- In dimension one the numerator is 1. -/
def lastPolynomial : List Int → List Int
  | [] => [1]
  | x :: previous => next (lastPolynomial previous) x (x * (product previous))

/-- The full recurrence before division by `1-z`, as in the paper's Eq. (12).
It is an identity at *every* choice of integer values for all the variables. -/
theorem numerator_recurrence (previous : List Int) (x z : Int) :
    let s := x * (product previous)
    let p := lastPolynomial previous
    (1-z) * evaluate (lastPolynomial (x :: previous)) z =
      (1-s*z)*evaluate p x - z*z*(1-s)*evaluate p (x*z) := by
  dsimp only
  simp only [lastPolynomial, next, evaluate, evaluate_scale]
  have h := congrArg (fun t : Int => (z*(1-x*(product previous)))*t)
    (lift_identity (lastPolynomial previous) x z)
  dsimp only at h
  normalize_ints

/-- Prefixes of `2m` minus signs have product 1. -/
private theorem even_prefix_product (m : Nat) :
    product (List.replicate (2*m) (-1 : Int)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Nat.mul_succ, List.replicate_succ, product, ih]

/-- Holding the final variable free, the numerator alternates between a
constant and a linear polynomial as the length of a signed prefix changes. -/
theorem prefix_shapes (m : Nat) :
    lastPolynomial (List.replicate (2*m) (-1 : Int)) = [(-1)^m] ∧
    lastPolynomial (List.replicate (2*m+1) (-1 : Int)) = [(-1)^m, 2*(-1)^m] := by
  induction m with
  | zero => decide
  | succ m ih =>
    have he : lastPolynomial (List.replicate (2*(m+1)) (-1 : Int)) = [(-1)^(m+1)] := by
      change lastPolynomial ((-1) :: (-1) :: List.replicate (2*m) (-1 : Int)) = [(-1)^(m+1)]
      rw [lastPolynomial, ← List.replicate_succ, ih.2]
      simp [List.replicate_succ, product, even_prefix_product, next, scale, evaluate, Int.pow_succ]
      omega
    refine ⟨he, ?_⟩
    rw [List.replicate_succ, lastPolynomial, he]
    simp [next, geometricLift, evaluate, scale, even_prefix_product]

/-- The univariate numerator includes the empty tuple convention `α₀=1`. -/
def alpha : Nat → Int → Int
  | 0, _ => 1
  | d+1, q => evaluate (lastPolynomial (List.replicate d q)) q

theorem alpha_even (m : Nat) : alpha (2*m) (-1) = (-1)^m := by
  cases m with
  | zero => rfl
  | succ m =>
    change evaluate (lastPolynomial (List.replicate (2*m+1) (-1 : Int))) (-1) = (-1)^(m+1)
    rw [(prefix_shapes m).2]
    simp [evaluate, Int.pow_succ]
    omega

theorem alpha_odd (m : Nat) : alpha (2*m+1) (-1) = (-1)^m := by
  simp [alpha, (prefix_shapes m).1, evaluate]

theorem alpha_minus_one (d : Nat) : alpha d (-1) = (-1)^(d/2) := by
  cases Nat.mod_two_eq_zero_or_one d with
  | inl h =>
    have e : d = 2*(d/2) := by omega
    conv => lhs; rw [e]
    exact alpha_even _
  | inr h =>
    have e : d = 2*(d/2)+1 := by omega
    conv => lhs; rw [e]
    exact alpha_odd _

end Durfee
