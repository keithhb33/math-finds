import Durfee.Multiplicity

namespace Durfee
open Multiplicity

/-- Trailing zero coefficients may be suppressed in the numerical recurrence. -/
private inductive Padded : List Int → List Int → Prop where
  | nil : Padded [] []
  | zero {p} : Padded [] p → Padded [] (0::p)
  | cons {p r} (a : Int) : Padded p r → Padded (a::p) (a::r)

private theorem padded_value {p r : List Int} (hp : Padded p r) (z : Int) :
    evaluate p z = evaluate r z := by
  induction hp with
  | nil => rfl
  | zero _ ih => simp only [evaluate] at ih ⊢; rw [← ih]; simp
  | cons _ _ ih => simp [evaluate, ih]

private theorem padded_zero (p : List Int) : Padded [] (p.map (fun _ => (0:Int))) := by
  induction p with
  | nil => exact .nil
  | cons _ _ ih => exact .zero ih

private theorem padded_scale {p r : List Int} (hp : Padded p r) (c : Int) :
    Padded (scale c p) (r.map (fun t => c*t)) := by
  by_cases h : c = 0
  · simpa [h, scale] using padded_zero r
  · simp only [scale, if_neg h]
    induction hp with
    | nil => exact .nil
    | zero _ ih => simp only [List.map_cons, Int.mul_zero]; exact .zero ih
    | cons _ _ ih => exact .cons _ ih

private def rawLift (x : Int) : List Int → List Int
  | [] => []
  | a :: p => evaluate (a::p) x :: (rawLift x p).map (fun t => x*t)

private theorem padded_lift {p r : List Int} (hp : Padded p r) (x : Int) :
    Padded (geometricLift x p) (rawLift x r) := by
  induction hp with
  | nil => exact .nil
  | zero h ih =>
    simp only [geometricLift, rawLift]
    have hv := padded_value (Padded.zero h) x
    rw [← hv]; apply Padded.zero
    simpa [geometricLift, scale] using padded_scale ih x
  | cons a h ih =>
    simp only [geometricLift, rawLift, padded_value (Padded.cons a h) x]
    exact .cons _ (padded_scale ih x)

private def rawNext (p : List Int) (x s : Int) : List Int :=
  evaluate p x :: (rawLift x p).map (fun t => (1-s)*t)

private theorem padded_next {p r : List Int} (hp : Padded p r) (x s : Int) :
    Padded (next p x s) (rawNext r x s) := by
  simp only [next, rawNext, padded_value hp x]
  exact .cons _ (padded_scale (padded_lift hp x) _)

/-- Evaluate the last variable of a bivariate coefficient list at the first variable. -/
private def diagonal : List (List Int) → List Int
  | [] => []
  | a :: p => addCoeffs a (0 :: diagonal p)

private def specialize (p : List (List Int)) (x : Int) := p.map (fun a => evaluate a x)

private theorem diagonal_value (p : List (List Int)) (x : Int) :
    evaluate (diagonal p) x = evaluate (specialize p x) x := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [diagonal, evaluate_add, evaluate, specialize, ih]

private def symbolicLift : List (List Int) → List (List Int)
  | [] => []
  | a :: p => diagonal (a::p) :: (symbolicLift p).map (fun t => 0::t)

private theorem lift_value (p : List (List Int)) (x : Int) :
    specialize (symbolicLift p) x = rawLift x (specialize p x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [symbolicLift, specialize, List.map_cons, List.map_map, Function.comp_apply,
      diagonal_value, rawLift, evaluate, Int.zero_add, List.cons.injEq]
    constructor
    · trivial
    · simpa [evaluate, specialize, List.map_map, Function.comp_def] using
        congrArg (List.map (fun t : Int => x*t)) ih

/-- Polynomial `1−X^k`. -/
private def factor (k : Nat) := addCoeffs [1] (shift k [-1])

private theorem factor_value (k : Nat) (x : Int) : evaluate (factor k) x = 1-x^k := by
  simp [factor, evaluate_add, evaluate_shift, evaluate]; omega

private def family : Nat → List (List Int)
  | 0 => [[1]]
  | k+1 => diagonal (family k) :: (symbolicLift (family k)).map (mulCoeffs (factor (k+1)))

private theorem product_replicate (x : Int) (k : Nat) : product (List.replicate k x) = x^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, product, ih, Int.pow_succ, Int.mul_comm]

private theorem family_fits (k : Nat) (x : Int) :
    Padded (lastPolynomial (List.replicate k x)) (specialize (family k) x) := by
  induction k with
  | zero => simpa [lastPolynomial, specialize, family, evaluate] using (Padded.cons 1 Padded.nil)
  | succ k ih =>
    rw [List.replicate_succ, lastPolynomial, product_replicate]
    have hf : specialize (family (k+1)) x = rawNext (specialize (family k) x) x (x*x^k) := by
      simp only [family, specialize, List.map_cons, diagonal_value, rawNext, List.cons.injEq,
        List.map_map, Function.comp_def, evaluate_mul, factor_value, Int.pow_succ]
      constructor
      · trivial
      · have hl := congrArg (List.map (fun t : Int => (1-x*x^k)*t)) (lift_value (family k) x)
        simpa [specialize, List.map_map, Function.comp_def, Int.mul_comm] using hl
    rw [hf]
    exact padded_next ih _ _

/-- The integer-coefficient polynomial obtained by specializing all coordinates
of the original multivariate Durfee numerator to the same indeterminate. -/
def alphaPolynomial : Nat → List Int
  | 0 => [1]
  | k+1 => diagonal (family k)

theorem evaluate_alphaPolynomial (d : Nat) (x : Int) :
    evaluate (alphaPolynomial d) x = alpha d x := by
  cases d with
  | zero => simp [alphaPolynomial, evaluate, alpha]
  | succ k => exact (diagonal_value (family k) x).trans (padded_value (family_fits k x) x).symm

end Durfee
