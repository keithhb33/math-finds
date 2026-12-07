import Durfee.AlphaPolynomial

namespace Durfee

open Convolution Multiplicity

/-- The coefficient list for the numerator polynomial in equation (21). -/
def partitionNumeratorPolynomial (k : Nat) : List Int :=
  phiPolynomial alphaPolynomial k

/-- The constructed coefficients agree at every integer with the original
    Gaussian convolution of the Durfee numerators. -/
theorem evaluate_partitionNumerator (k : Nat) (q : Int) :
    evaluate (partitionNumeratorPolynomial k) q = phiNumerator k q :=
  phiPolynomial_agrees alphaPolynomial evaluate_alphaPolynomial k q

/-- The derivative of the odd numerator at -1 has this nonzero exact value. -/
theorem odd_numerator_derivative (h : Nat) :
    slope (partitionNumeratorPolynomial (2*h+1)) = (-2 : Int)^h :=
  exact_derivative alphaPolynomial evaluate_alphaPolynomial h

/-- The linear polynomial q+1 divides the odd numerator exactly once. -/
theorem odd_numerator_factor_once (h : Nat) :
    (∃ r : List Int, ∀ q : Int, phiNumerator (2*h+1) q = (q+1)*evaluate r q) ∧
    ¬ (∃ r : List Int, ∀ q : Int, phiNumerator (2*h+1) q = (q+1)*(q+1)*evaluate r q) :=
  factor_once alphaPolynomial evaluate_alphaPolynomial h

end Durfee
