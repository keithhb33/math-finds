import Std
import Durfee.Alpha

namespace Durfee.Convolution

/-- Gaussian coefficients at an integer argument, using the polynomial Pascal identity.
The zero row also specifies the coefficients outside the triangle. -/
def gaussian (q : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, j + 1 => gaussian q n j + q ^ (j + 1) * gaussian q n (j + 1)

private theorem one_pow (j : Nat) : (1 : Int)^j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Int.pow_succ, ih]; rfl

private theorem sign_even (j : Nat) : (-1 : Int) ^ (2*j) = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega, Int.pow_succ, Int.pow_succ, ih]
    rfl

private theorem sign_odd (j : Nat) : (-1 : Int) ^ (2*j+1) = -1 := by
  rw [Int.pow_succ, sign_even]
  decide

/-- The four parities of the Gaussian coefficient at minus one.
At plus one, the same Pascal recurrence gives the ordinary binomial coefficient. -/
theorem gaussian_at_neg_one (n : Nat) :
    (∀ j, gaussian (-1) (2*n) (2*j) = gaussian 1 n j) ∧
    (∀ j, gaussian (-1) (2*n) (2*j+1) = 0) ∧
    (∀ j, gaussian (-1) (2*n+1) (2*j) = gaussian 1 n j) ∧
    (∀ j, gaussian (-1) (2*n+1) (2*j+1) = gaussian 1 n j) := by
  have odd_from_even (a : Nat)
      (he : ∀ j, gaussian (-1) (2*a) (2*j) = gaussian 1 a j)
      (ho : ∀ j, gaussian (-1) (2*a) (2*j+1) = 0) :
      (∀ j, gaussian (-1) (2*a+1) (2*j) = gaussian 1 a j) ∧
      (∀ j, gaussian (-1) (2*a+1) (2*j+1) = gaussian 1 a j) := by
    constructor
    · intro j
      cases j with
      | zero => cases a <;> rfl
      | succ j =>
        rw [show 2*(j+1) = (2*j+1)+1 by omega, gaussian, ho]
        rw [show 2*j+1+1 = 2*(j+1) by omega, sign_even, he]
        simp
    · intro j
      rw [gaussian, he, ho]
      simp
  induction n with
  | zero =>
    have he : ∀ j, gaussian (-1) (2*0) (2*j) = gaussian 1 0 j := by
      intro j
      cases j <;> rfl
    have ho : ∀ j, gaussian (-1) (2*0) (2*j+1) = 0 := by
      intro j
      rfl
    exact ⟨he, ho, odd_from_even _ he ho⟩
  | succ n ih =>
    obtain ⟨_, _, he', ho'⟩ := ih
    have he : ∀ j, gaussian (-1) (2*(n+1)) (2*j) = gaussian 1 (n+1) j := by
      intro j
      cases j with
      | zero => rfl
      | succ j =>
        rw [show 2*(n+1) = (2*n+1)+1 by omega,
          show 2*(j+1) = (2*j+1)+1 by omega, gaussian, ho']
        rw [show 2*j+1+1 = 2*(j+1) by omega, sign_even, he', gaussian, one_pow]
    have ho : ∀ j, gaussian (-1) (2*(n+1)) (2*j+1) = 0 := by
      intro j
      rw [show 2*(n+1) = (2*n+1)+1 by omega, gaussian, he', ho', sign_odd]
      omega
    exact ⟨he, ho, odd_from_even _ he ho⟩


/-- Sum over indices strictly below the supplied bound. -/
def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_pairs (n : Nat) (f : Nat → Int) :
    sum (2*n) f = sum n (fun i => f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, sum, sum, ih, sum]
    omega

theorem sum_first (n : Nat) (f : Nat → Int) :
    sum (n+1) f = f 0 + sum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    change sum (n+1) f + f (n+1) = f 0 + (sum n _ + f (n+1))
    rw [ih, Int.add_assoc]

theorem sum_add (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_scale (n : Nat) (f : Nat → Int) (c : Int) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, Int.add_mul]

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih]

theorem gaussian_above (q : Int) (n j : Nat) (h : n < j) : gaussian q n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [gaussian, ih j (by omega), ih (j+1) (by omega)]; simp

theorem binomial_row_sum (n : Nat) : sum (n+1) (gaussian 1 n) = (2 : Int)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_first]
    have hrec (j : Nat) :
        gaussian 1 (n+1) (j+1) = gaussian 1 n j + gaussian 1 n (j+1) := by
      rw [gaussian, one_pow, Int.one_mul]
    simp only [hrec, sum_add]
    have hshift := sum_first (n+1) (gaussian 1 n)
    have htail : sum (n+1+1) (gaussian 1 n) = sum (n+1) (gaussian 1 n) := by
      rw [sum, gaussian_above _ _ _ (by omega), Int.add_zero]
    rw [htail] at hshift
    have hzero : gaussian 1 n 0 = 1 := by cases n <;> rfl
    rw [hzero, ih] at hshift
    rw [gaussian, ih, Int.pow_succ]
    omega

/-- Equation (21) evaluated at q = −1. The input gives the values of the alpha polynomials. -/
def phi (A : Nat → Int) (k : Nat) : Int :=
  sum (k+1) (fun d => gaussian (-1) k d * (-1)^d * A d * A (k-d))

theorem int_pow_add (z : Int) (a b : Nat) : z^(a+b) = z^a*z^b := by
  induction b with
  | zero => simp [Int.pow_zero]
  | succ b ih =>
    rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ z b, Int.mul_assoc]

private theorem two_sign (n : Nat) : (2:Int)^n * (-1)^n = (-2)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ (-1), Int.pow_succ (-2), ← ih]
    rw [show (-2:Int) = 2 * (-1) by decide]
    ac_rfl

/-- The even evaluation of (21) only uses alpha at even indices. -/
theorem phi_even (A : Nat → Int) (hA : ∀ j, A (2*j) = (-1)^j) (n : Nat) :
    phi A (2*n) = (-2)^n := by
  let f := fun d => gaussian (-1) (2*n) d * (-1)^d * A d * A (2*n-d)
  change sum (2*n+1) f = _
  obtain ⟨he, ho, _, _⟩ := gaussian_at_neg_one n
  have hodd (j : Nat) : f (2*j+1) = 0 := by simp [f, ho]
  have hlast : sum (2*(n+1)) f = sum (2*n+1) f := by
    rw [show 2*(n+1) = (2*n+1)+1 by omega, sum, hodd, Int.add_zero]
  rw [← hlast, sum_pairs]
  have hterms (j : Nat) (hj : j < n+1) :
      f (2*j) + f (2*j+1) = gaussian 1 n j * (-1)^n := by
    rw [hodd, Int.add_zero]
    change gaussian (-1) (2*n) (2*j) * (-1)^(2*j) * A (2*j) * A (2*n-2*j) = _
    rw [he, sign_even, Int.mul_one, hA, show 2*n-2*j = 2*(n-j) by omega, hA,
      Int.mul_assoc, ← int_pow_add, show j+(n-j)=n by omega]
  rw [sum_congr _ hterms, sum_scale, binomial_row_sum, two_sign]

/-- When successive alpha values at even/odd indices agree, consecutive terms
of (21) in odd degree cancel in pairs. -/
theorem phi_odd (A : Nat → Int) (hA : ∀ j, A (2*j+1) = A (2*j)) (n : Nat) :
    phi A (2*n+1) = 0 := by
  let f := fun d => gaussian (-1) (2*n+1) d * (-1)^d * A d * A (2*n+1-d)
  change sum (2*n+1+1) f = 0
  rw [show 2*n+1+1 = 2*(n+1) by omega, sum_pairs]
  obtain ⟨_, _, he, ho⟩ := gaussian_at_neg_one n
  have hterms (j : Nat) (hj : j < n+1) : f (2*j) + f (2*j+1) = 0 := by
    dsimp [f]
    rw [he, ho, sign_even, sign_odd, Int.mul_one,
      show 2*n+1-2*j = 2*(n-j)+1 by omega,
      show 2*n+1-(2*j+1) = 2*(n-j) by omega, hA, hA]
    simp [Int.neg_mul]; omega
  rw [sum_congr _ hterms, sum_zero]

/-- The original numerator from equation (21), at any integer argument. -/
def phiNumerator (k : Nat) (q : Int) : Int :=
  sum (k+1) (fun d => gaussian q k d * q^d * alpha d q * alpha (k-d) q)

theorem numerator_even (n : Nat) : phiNumerator (2*n) (-1) = (-2)^n :=
  phi_even (fun j => alpha j (-1)) alpha_even n

theorem numerator_odd (n : Nat) : phiNumerator (2*n+1) (-1) = 0 :=
  phi_odd (fun j => alpha j (-1)) (fun j => (alpha_odd j).trans (alpha_even j).symm) n

theorem phi_minus_one (k : Nat) :
    phiNumerator k (-1) = if k % 2 = 0 then (-2)^(k/2) else 0 := by
  by_cases h : k % 2 = 0
  · simp only [h, if_true]
    calc
      phiNumerator k (-1) = phiNumerator (2*(k/2)) (-1) :=
        congrArg (fun t => phiNumerator t (-1)) (by omega)
      _ = _ := numerator_even (k/2)
  · simp only [h, if_false]
    rw [show k = 2*(k/2)+1 by omega]
    exact numerator_odd _

end Durfee.Convolution
