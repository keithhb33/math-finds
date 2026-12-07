# Root-of-unity evaluations for Durfee triangles

Sharan and Straub count partitions whose largest staircase-shaped subdiagram has exactly k rows. Section 6 of their 2026 *Journal of Combinatorial Theory, Series A* paper predicts the values at −1 of two polynomials used to count those partitions. This directory contains a proof of the prediction for every rank.

[Research note (PDF)](paper/result.pdf) · [LaTeX source](paper/result.tex) · [Original paper (PDF)](original/sharan-straub.pdf) · [Literature check](prior-art.md) · [Lean project](lean)

For every nonnegative integer r, the formulas are

$$
\alpha_{2r}(-1)=\alpha_{2r+1}(-1)=(-1)^r,\qquad
\varphi_{2r}(-1)=(-2)^r,\qquad
\varphi_{2r+1}(-1)=0.
$$

The authors already proved the last equality. The note determines the derivative there as well, giving $\varphi'_{2r+1}(-1)=(-2)^r$. Thus exactly one copy of $1+q$ cancels from the odd-rank generating function when its denominator contains this factor. For example, at ranks six and seven, the denominator supplied by the original formula has three copies of $1+q$. All three survive in rank six and two survive in rank seven.

The paper also determines the **smallest eventual quasiperiod** of the count $R_k(n)$. This is the smallest number of residue classes in a description that uses one polynomial in $n$ on each class once $n$ is sufficiently large. It is $\operatorname{lcm}(1,\ldots,k)$ for every positive $k$ except $k=3$, when it equals 3. The original paper gives this as an available period and identifies the rank-three reduction. The new proof shows why no smaller period can work at any rank.

Theorem 1.1 of the note gives a reduction at every primitive root of unity. For a primitive mth root, rank $am+b$ reduces to rank b, where $0\le b<m$. This identifies additional factors that every recurrence for the partition counts must retain. The full minimal-denominator conjecture remains open.

## Verification

The signed evaluations use a division-free form of the multivariate numerator recurrence (equation (12) in the source) and the Gaussian convolution in its equation (21). With Lean 4.19.0 installed, run the following commands in the project directory.

```sh
cd lean
lake build
lake env lean Audit.lean
```

The independent polynomial check uses Python and SymPy. From this directory, run the command below to reproduce the checks through rank 34. It reconstructs numerator polynomials from the source recurrence and works modulo exact cyclotomic polynomials.

```sh
python checks/check_polynomials.py 34
```

See the [research note](paper/result.pdf) for the complete proof for arbitrary complex roots of unity and the consequences for recurrence and quasiperiod. The Lean coverage for these extensions is described in the [formalization guide](lean/README.md).
