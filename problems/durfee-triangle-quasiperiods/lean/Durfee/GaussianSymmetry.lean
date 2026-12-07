import Durfee.Convolution

namespace Durfee.Convolution

private theorem gaussian_step (q : Int) (n j : Nat) :
    gaussian q (n+1) (j+1) = gaussian q n j + q^(j+1)*gaussian q n (j+1) := rfl

private theorem gaussian_zero_index (q : Int) (n : Nat) : gaussian q n 0 = 1 := by
  cases n <;> rfl

private theorem gaussian_diagonal (q : Int) (n : Nat) : gaussian q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gaussian, ih, gaussian_above _ _ _ (by omega)]; simp

/-- The second q-Pascal identity follows by expanding two neighboring terms
using the two versions of q-Pascal in opposite orders. -/
theorem gaussian_pascal_alt (q : Int) (n j : Nat) (hj : j ≤ n) :
    gaussian q (n+1) (j+1) = q^(n-j) * gaussian q n j + gaussian q n (j+1) := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    simp [gaussian]
  | succ n ih =>
    by_cases edge : j = n+1
    · subst j
      rw [gaussian_diagonal, gaussian_diagonal, gaussian_above _ _ _ (by omega)]
      simp
    · have hj' : j ≤ n := by omega
      cases j with
      | zero =>
        change gaussian q (n+1) 0 + q^1 * gaussian q (n+1) 1 =
          q^(n+1) * gaussian q (n+1) 0 + gaussian q (n+1) 1
        conv => lhs; rw [ih 0 (by omega)]
        conv => rhs; rw [gaussian_step q n 0]
        simp [gaussian_zero_index, Int.pow_succ, Int.mul_add, Int.mul_comm,
          Int.add_comm, Int.add_left_comm]
      | succ j =>
        change gaussian q (n+1) (j+1) + q^(j+2) * gaussian q (n+1) (j+2) =
          q^(n+1-(j+1)) * gaussian q (n+1) (j+1) + gaussian q (n+1) (j+2)
        conv => lhs; rw [ih j (by omega), ih (j+1) (by omega)]
        conv => rhs; rw [gaussian_step q n j, gaussian_step q n (j+1)]
        have powers : q^(j+2) * q^(n-(j+1)) = q^(n-j) * q^(j+1) := by
          rw [← int_pow_add, ← int_pow_add]
          congr 1
          omega
        simp only [show n+1-(j+1) = n-j by omega, Int.mul_add, ← Int.mul_assoc, show j+1+1=j+2 by omega, powers]
        omega

theorem gaussian_symmetric (q : Int) (n j : Nat) (hj : j ≤ n) :
    gaussian q n j = gaussian q n (n-j) := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => simp [gaussian_diagonal, gaussian_zero_index]
    | succ j =>
      by_cases edge : j = n
      · subst j
        simp [gaussian_diagonal, gaussian_zero_index]
      · have h : j < n := by omega
        have upper : n+1-(j+1) = (n-j-1)+1 := by omega
        rw [upper, gaussian_pascal_alt q n (n-j-1) (by omega)]
        rw [show n-(n-j-1) = j+1 by omega, gaussian_step q n j]
        rw [ih j (by omega), ih (j+1) (by omega)]
        rw [show n-(j+1) = n-j-1 by omega, show n-j-1+1 = n-j by omega, Int.add_comm]

end Durfee.Convolution
