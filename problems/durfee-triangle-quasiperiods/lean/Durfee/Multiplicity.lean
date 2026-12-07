import Durfee.GaussianSymmetry

namespace Durfee.Multiplicity

open Durfee.Convolution

private theorem evenSign (j : Nat) : (-1 : Int) ^ (2*j) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega, Int.pow_succ, Int.pow_succ, ih]
    rfl

private theorem oddSign (j : Nat) : (-1 : Int) ^ (2*j+1) = -1 := by
  rw [Int.pow_succ, evenSign]
  rfl

private theorem oppositeSigns (h j : Nat) (hj : j ≤ 2*h+1) :
    (-1 : Int) ^ (2*h+1-j) = -((-1 : Int)^j) := by
  have cases' : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
  rcases cases' with he | ho
  · have hc : 2*h+1-j = 2*(h-j/2)+1 := by omega
    rw [hc, oddSign, he, evenSign]
  · have hc : 2*h+1-j = 2*(h-j/2) := by omega
    rw [hc, evenSign, ho, oddSign]
    rfl

/-- An antisymmetric row of even length sums to zero. -/
theorem sum_opposites (h : Nat) (f : Nat → Int)
    (hf : ∀ j, j ≤ 2*h+1 → f (2*h+1-j) = -(f j)) :
    sum (2*h+2) f = 0 := by
  induction h generalizing f with
  | zero =>
    have hz := hf 0 (by decide)
    simp [sum] at hz ⊢
    omega
  | succ h ih =>
    let g (j : Nat) := f (j+1)
    have hg (j : Nat) (hj : j ≤ 2*h+1) : g (2*h+1-j) = -(g j) := by
      simpa only [g, show 2*h+1-j+1 = 2*(h+1)+1-(j+1) by omega] using
        hf (j+1) (by omega)
    have hmiddle := ih g hg
    have hend := hf 0 (by omega)
    rw [Nat.sub_zero] at hend
    rw [show 2*(h+1)+2 = (2*(h+1)+1)+1 by omega, sum,
      show 2*(h+1)+1 = (2*h+2)+1 by omega, sum_first]
    change f 0 + sum (2*h+2) g + f ((2*h+2)+1) = 0
    rw [hmiddle, show 2*h+2+1 = 2*(h+1)+1 by omega, hend]
    omega

/-- If W_j = W_(2h+1-j), the terms involving W'_j(-1) all cancel. -/
theorem symmetric_derivatives_cancel (h : Nat) (w : Nat → Int)
    (hw : ∀ j, j ≤ 2*h+1 → w (2*h+1-j) = w j) :
    sum (2*h+2) (fun j => (-1 : Int)^j * w j) = 0 := by
  apply sum_opposites
  intro j hj
  rw [oppositeSigns _ _ hj, hw _ hj, Int.neg_mul]

private theorem twoSign (n : Nat) : (2 : Int)^n * (-1)^n = (-2)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ (-1), Int.pow_succ (-2), ← ih,
      show (-2 : Int) = 2 * (-1) by decide]
    ac_rfl

/-- The derivative of q^j at -1, including the constant term j=0. -/
def powerDerivative (j : Nat) : Int := -(j : Int) * (-1)^j

/-- The signed value of the symmetric factor
    [k choose j]_q α_j(q) α_(k-j)(q) at q=-1, using the proved α-values. -/
def weight (k j : Nat) : Int :=
  gaussian (-1) k j * (-1)^(j/2) * (-1)^((k-j)/2)

private theorem adjacentWeights (h a : Nat) (ha : a ≤ h) :
    weight (2*h+1) (2*a) = gaussian 1 h a * (-1)^h ∧
    weight (2*h+1) (2*a+1) = gaussian 1 h a * (-1)^h := by
  obtain ⟨_, _, he, ho⟩ := gaussian_at_neg_one h
  have h1 : (2*a)/2 = a := by omega
  have h2 : (2*a+1)/2 = a := by omega
  have h3 : (2*h+1-2*a)/2 = h-a := by omega
  have h4 : (2*h+1-(2*a+1))/2 = h-a := by omega
  have hp : (-1 : Int)^a * (-1)^(h-a) = (-1)^h := by
    rw [← int_pow_add, show a+(h-a) = h by omega]
  constructor
  · rw [weight, he, h1, h3, Int.mul_assoc, hp]
  · rw [weight, ho, h2, h4, Int.mul_assoc, hp]

/-- The formal product-rule sum for the derivative of equation (21) at -1.
    Only the symmetry of the derivatives of the factors W_j(q) is needed. -/
def convolutionDerivative (k : Nat) (weightDerivative : Nat → Int) : Int :=
  sum (k+1) (fun j => powerDerivative j * weight k j +
    (-1)^j * weightDerivative j)

/-- At odd index the derivative sum equals (-2)^h for every h.
    The input supplies the derivatives of the symmetric Gaussian-alpha factors. -/
theorem odd_convolution_derivative (h : Nat) (w : Nat → Int)
    (hw : ∀ j, j ≤ 2*h+1 → w (2*h+1-j) = w j) :
    convolutionDerivative (2*h+1) w = (-2 : Int)^h := by
  unfold convolutionDerivative
  rw [sum_add, symmetric_derivatives_cancel h w hw, Int.add_zero,
    show 2*h+1+1 = 2*(h+1) by omega, sum_pairs]
  have term (a : Nat) (ha : a < h+1) :
      powerDerivative (2*a) * weight (2*h+1) (2*a) +
        powerDerivative (2*a+1) * weight (2*h+1) (2*a+1) =
      gaussian 1 h a * (-1)^h := by
    obtain ⟨he, ho⟩ := adjacentWeights h a (by omega)
    rw [he, ho, powerDerivative, powerDerivative, evenSign, oddSign]
    simp only [Int.mul_one, Int.mul_neg, Int.neg_neg, Int.natCast_succ]
    rw [← Int.add_mul]
    have hc : -((2*a : Nat) : Int) + (↑(2*a) + 1) = 1 := by omega
    rw [hc, Int.one_mul]
  rw [sum_congr _ term, sum_scale, binomial_row_sum, twoSign]

/-- A coefficient list encodes a polynomial in ascending degree order.
    Horner evaluation specializes its value and formal derivative at -1. -/
def atMinusOne : List Int → Int
  | [] => 0
  | c :: cs => c - atMinusOne cs

def slope : List Int → Int
  | [] => 0
  | _ :: cs => atMinusOne cs - slope cs

def addCoeffs : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: addCoeffs xs ys

private theorem addition (xs ys : List Int) :
    atMinusOne (addCoeffs xs ys) = atMinusOne xs + atMinusOne ys ∧
    slope (addCoeffs xs ys) = slope xs + slope ys := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs, atMinusOne, slope]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoeffs, atMinusOne, slope]
    | cons y ys =>
      obtain ⟨hv, hd⟩ := ih ys
      simp only [addCoeffs, atMinusOne, slope, hv, hd]
      omega

/-- Multiplication by a monomial q^j. -/
def shift : Nat → List Int → List Int
  | 0, p => p
  | j+1, p => 0 :: shift j p

private theorem monomial (j : Nat) (p : List Int) :
    atMinusOne (shift j p) = (-1 : Int)^j * atMinusOne p ∧
    slope (shift j p) = powerDerivative j * atMinusOne p + (-1)^j * slope p := by
  induction j with
  | zero => simp [shift, powerDerivative, Int.pow_zero]
  | succ j ih =>
    obtain ⟨hv, hd⟩ := ih
    simp only [shift, atMinusOne, slope, hv, hd, powerDerivative, Int.pow_succ,
      Int.natCast_succ]
    simp [Int.mul_neg, Int.neg_mul, Int.add_mul]
    omega

/-- The finite polynomial sum Σ_{j<bound} q^j W_j(q) from equation (21). -/
def weightedPolynomial (w : Nat → List Int) : Nat → List Int
  | 0 => []
  | n+1 => addCoeffs (weightedPolynomial w n) (shift n (w n))

private theorem weighted_evaluation (n : Nat) (w : Nat → List Int) :
    atMinusOne (weightedPolynomial w n) =
      sum n (fun j => (-1 : Int)^j * atMinusOne (w j)) ∧
    slope (weightedPolynomial w n) =
      sum n (fun j => powerDerivative j * atMinusOne (w j) + (-1)^j * slope (w j)) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hv, hd⟩ := ih
    obtain ⟨ha, da⟩ := addition (weightedPolynomial w n) (shift n (w n))
    obtain ⟨hm, dm⟩ := monomial n (w n)
    exact ⟨by simpa only [weightedPolynomial, sum, hm, hv] using ha,
      by simpa only [weightedPolynomial, sum, dm, hd] using da⟩

/-- The odd polynomial has a simple zero with the exact stated derivative.
    The two hypotheses identify the symmetric factor W_j in the authors'
    equation (21) and its value computed from the alpha and Gaussian factors. -/
theorem odd_polynomial_evaluation (h : Nat) (w : Nat → List Int)
    (hsym : ∀ j, j ≤ 2*h+1 → w (2*h+1-j) = w j)
    (hval : ∀ j, j ≤ 2*h+1 → atMinusOne (w j) = weight (2*h+1) j) :
    atMinusOne (weightedPolynomial w (2*h+2)) = 0 ∧
    slope (weightedPolynomial w (2*h+2)) = (-2 : Int)^h := by
  obtain ⟨hv, hd⟩ := weighted_evaluation (2*h+2) w
  constructor
  · rw [hv]
    apply symmetric_derivatives_cancel
    intro j hj
    rw [hsym j hj]
  · rw [hd]
    calc
      _ = convolutionDerivative (2*h+1) (fun j => slope (w j)) := by
        apply sum_congr
        intro j hj
        rw [hval j (by omega)]
      _ = _ := odd_convolution_derivative _ _ (fun j hj => by rw [hsym j hj])

theorem evaluate_add (p r : List Int) (q : Int) :
    evaluate (addCoeffs p r) q = evaluate p q + evaluate r q := by
  induction p generalizing r with
  | nil => simp [addCoeffs, evaluate]
  | cons x xs ih =>
    cases r with
    | nil => simp [addCoeffs, evaluate]
    | cons y ys => simp only [addCoeffs, evaluate, ih, Int.mul_add]; omega

theorem evaluate_shift (j : Nat) (p : List Int) (q : Int) :
    evaluate (shift j p) q = q^j * evaluate p q := by
  induction j with
  | zero => simp [shift, Int.pow_zero]
  | succ j ih => simp [shift, evaluate, ih, Int.pow_succ, Int.mul_left_comm, Int.mul_assoc]

private theorem value_agrees (p : List Int) : atMinusOne p = evaluate p (-1) := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [atMinusOne, evaluate, ih, Int.sub_eq_add_neg]

/-- Multiplication of two ordinary integer polynomials in coefficient form. -/
def mulCoeffs : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => addCoeffs (ys.map (fun y => x*y)) (0 :: mulCoeffs xs ys)

theorem evaluate_scale_map (p : List Int) (c q : Int) :
    evaluate (p.map (fun y => c*y)) q = c * evaluate p q := by
  induction p with
  | nil => simp [evaluate]
  | cons x xs ih => simp [evaluate, ih, Int.mul_add, Int.mul_left_comm]

theorem evaluate_mul (p r : List Int) (q : Int) :
    evaluate (mulCoeffs p r) q = evaluate p q * evaluate r q := by
  induction p with
  | nil => simp [mulCoeffs, evaluate]
  | cons x xs ih =>
    simp [mulCoeffs, evaluate_add, evaluate_scale_map, evaluate, ih, Int.add_mul, Int.mul_assoc]

/-- The Gaussian binomial polynomial defined by its polynomial Pascal recurrence. -/
def gaussianPolynomial : Nat → Nat → List Int
  | 0, 0 => [1]
  | 0, _+1 => []
  | _+1, 0 => [1]
  | n+1, j+1 => addCoeffs (gaussianPolynomial n j) (shift (j+1) (gaussianPolynomial n (j+1)))

private theorem evaluate_gaussian (n j : Nat) (q : Int) :
    evaluate (gaussianPolynomial n j) q = gaussian q n j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [gaussianPolynomial, evaluate, gaussian]
  | succ n ih =>
    cases j <;> simp [gaussianPolynomial, evaluate, evaluate_add, evaluate_shift, gaussian, ih]

/-- Complementary indices give literally the same coefficient list. -/
def weightPolynomial (A : Nat → List Int) (k j : Nat) : List Int :=
  let i := min j (k-j)
  let l := max j (k-j)
  mulCoeffs (gaussianPolynomial k i) (mulCoeffs (A i) (A l))

private theorem weight_symmetric (A : Nat → List Int) (k j : Nat) (hj : j ≤ k) :
    weightPolynomial A k (k-j) = weightPolynomial A k j := by
  simp only [weightPolynomial, show k-(k-j)=j by omega, Nat.min_comm (k-j) j,
    Nat.max_comm (k-j) j]

private theorem weight_identity
    (A : Nat → List Int) (hA : ∀ d q, evaluate (A d) q = alpha d q)
    (k j : Nat) (hj : j ≤ k) (q : Int) :
    evaluate (weightPolynomial A k j) q = gaussian q k j * alpha j q * alpha (k-j) q := by
  simp only [weightPolynomial, evaluate_mul, evaluate_gaussian, hA]
  by_cases h : j ≤ k-j
  · simp only [Nat.min_eq_left h, Nat.max_eq_right h, Int.mul_assoc]
  · have h' : k-j ≤ j := by omega
    rw [Nat.min_eq_right h', Nat.max_eq_left h', ← gaussian_symmetric q k j hj]
    ac_rfl

/-- The coefficient polynomial for the numerator in equation (21). -/
def phiPolynomial (A : Nat → List Int) (k : Nat) : List Int :=
  weightedPolynomial (weightPolynomial A k) (k+1)

private theorem evaluate_weighted (n : Nat) (w : Nat → List Int) (q : Int) :
    evaluate (weightedPolynomial w n) q = sum n (fun j => q^j * evaluate (w j) q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weightedPolynomial, evaluate_add, evaluate_shift, ih, sum]

theorem phiPolynomial_agrees
    (A : Nat → List Int) (hA : ∀ d q, evaluate (A d) q = alpha d q) (k : Nat) (q : Int) :
    evaluate (phiPolynomial A k) q = phiNumerator k q := by
  rw [phiPolynomial, evaluate_weighted, phiNumerator]
  apply sum_congr
  intro j hj
  rw [weight_identity A hA k j (by omega)]
  ac_rfl

theorem exact_derivative
    (A : Nat → List Int) (hA : ∀ d q, evaluate (A d) q = alpha d q) (h : Nat) :
    slope (phiPolynomial A (2*h+1)) = (-2 : Int)^h := by
  apply (odd_polynomial_evaluation h _ (fun j hj => weight_symmetric A _ j hj) _).2
  intro j hj
  rw [value_agrees, weight_identity A hA _ _ hj, alpha_minus_one, alpha_minus_one]
  rfl

/-- Synthetic division by q+1, with remainder p(-1). -/
def divideLinear : List Int → List Int
  | [] => []
  | _ :: cs => atMinusOne cs :: divideLinear cs

theorem divideLinear_spec (p : List Int) (q : Int) :
    evaluate p q = atMinusOne p + (q+1)*evaluate (divideLinear p) q := by
  induction p with
  | nil => simp [evaluate, atMinusOne, divideLinear]
  | cons c p ih =>
    simp only [evaluate, atMinusOne, divideLinear]
    rw [ih]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_assoc, Int.mul_left_comm,
      Int.mul_comm]
    omega

private theorem quotient_at_neg_one (p : List Int) : atMinusOne (divideLinear p) = slope p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [divideLinear, atMinusOne, ih, slope]

/-- No polynomial whose first derivative at -1 is nonzero can have (q+1)^2
    as a factor. Here divisibility requires equality at every integer, so it
    allows any choice of trailing zero coefficients in the two polynomials. -/
theorem no_double_factor (p : List Int) (hv : atMinusOne p = 0) (hd : slope p ≠ 0) :
    ¬ ∃ r : List Int, ∀ q : Int, evaluate p q = (q+1)*(q+1)*evaluate r q := by
  rintro ⟨r, h⟩
  let t := 2 * slope p
  let q := t - 1
  have ht : t ≠ 0 := by dsimp [t]; omega
  have hq : q+1 = t := by dsimp [q]; omega
  have form := divideLinear_spec p q
  rw [hv, Int.zero_add, hq, h q, hq, Int.mul_assoc] at form
  have knot := Int.eq_of_mul_eq_mul_left ht form
  have lin := divideLinear_spec (divideLinear p) q
  rw [quotient_at_neg_one, hq, ← knot] at lin
  have eq : t*(evaluate r q - evaluate (divideLinear (divideLinear p)) q) = slope p := by
    rw [Int.mul_sub]; omega
  rw [show t = slope p * 2 by simp [t, Int.mul_comm], Int.mul_assoc] at eq
  have scaled : slope p * (2 * (evaluate r q - evaluate (divideLinear (divideLinear p)) q)) =
      slope p * 1 := by simpa using eq
  have absurd := Int.eq_of_mul_eq_mul_left hd scaled
  omega

private theorem negTwoPow_ne_zero (h : Nat) : ((-2 : Int)^h) ≠ 0 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Int.pow_succ, ne_eq, Int.mul_eq_zero]
    exact fun hzero => hzero.elim ih (by decide)

/-- Exact multiplicity formulated through polynomial factors. The first
    assertion supplies an actual integer-coefficient quotient. -/
theorem factor_once (A : Nat → List Int) (hA : ∀ d q, evaluate (A d) q = alpha d q)
    (h : Nat) :
    (∃ r : List Int, ∀ q : Int, phiNumerator (2*h+1) q = (q+1)*evaluate r q) ∧
    ¬ (∃ r : List Int, ∀ q : Int, phiNumerator (2*h+1) q = (q+1)*(q+1)*evaluate r q) := by
  let p := phiPolynomial A (2*h+1)
  have hv : atMinusOne p = 0 := by
    rw [value_agrees, phiPolynomial_agrees A hA, numerator_odd]
  have hd : slope p ≠ 0 := by
    rw [show slope p = (-2 : Int)^h from exact_derivative A hA h]
    exact negTwoPow_ne_zero h
  constructor
  · refine ⟨divideLinear p, fun q => ?_⟩
    simpa [p, phiPolynomial_agrees A hA, hv] using divideLinear_spec p q
  · rintro ⟨r, hr⟩
    apply no_double_factor p hv hd
    exact ⟨r, fun q => (phiPolynomial_agrees A hA _ q).trans (hr q)⟩

end Durfee.Multiplicity
