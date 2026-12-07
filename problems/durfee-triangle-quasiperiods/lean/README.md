# Formalization

Run `lake build` and `lake env lean Audit.lean` from this directory with Lean 4.19.0. The project uses Lean's standard library. Its main evaluation theorems quantify over every natural-number rank.

| Theorem | What Lean checks |
| --- | --- |
| `Durfee.numerator_recurrence` | The multivariate numerator construction satisfies equation (12) of Sharan and Straub for every integer assignment. |
| `Durfee.alpha_minus_one` | The signed evaluation of the auxiliary numerator at every rank. |
| `Durfee.Convolution.phi_minus_one` | The signed evaluation of the actual Gaussian convolution in equation (21) at every rank. |
| `Durfee.evaluate_partitionNumerator` | The constructed integer-coefficient polynomial agrees with that convolution at every integer input. |
| `Durfee.odd_numerator_derivative` | The derivative of the polynomial of rank $2r+1$ at $-1$ is $(-2)^r$. |
| `Durfee.odd_numerator_factor_once` | There is an integer-coefficient quotient by $q+1$ in odd rank, and a quotient by $(q+1)^2$ is impossible. |
| `Durfee.Gaps.periodic_numerator` | The normalized finite staircase sum reduces from rank $ma+b$ to $b$ for periodic gap weights. This is the combinatorial part of the general root-of-unity proof. |

The paper identifies the finite gap model with the original partition series and applies the complex root-of-unity form of the Gaussian binomial theorem. The unrestricted complex evaluations of both numerator families and the quasiperiod results have written proofs in the manuscript. The Lean project checks the specific signed predictions directly from the authors’ recurrences.
