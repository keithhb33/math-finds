# The sharp convergence bound for i-Mark({1,3},{2,3})

Nivasch and Rubinstein reported that guesses in this game appeared to converge within 26 steps when started at a positive multiple of six with a positive, zero, positive triple. The exact uniform bound is **23 steps**.

[Research note (PDF)](paper/restricted-convergence.pdf) · [LaTeX source](paper/restricted-convergence.tex) · [Original paper (PDF)](original/nivasch-rubinstein.pdf) · [Lean proof](lean) · [Literature check](prior-art.md)

A heap of size $n$ can move to $n-1$ or $n-3$ when nonnegative, or to $n/2$ or $n/3$ when the quotient is an integer and $n>0$. Its Grundy value is the least nonnegative integer missing from the values of the legal options. The authors’ guess procedure starts at $n=6k$, $k\ge1$, and assigns guessed values $(a,0,b)$ to the first three positions. Subsequent positions use guessed values for subtraction moves and the true values for division moves.

**Theorem.** For every $k\ge1$, $1\le a\le4$, and $1\le b\le3$, the guess agrees with the true value at every offset $j\ge23$. Agreement is consecutive from that point forward.

**Sharpness.** Start at heap 143,382 with the guess $(2,0,2)$. The true starting triple is $(3,0,1)$. The values are as follows.

| Offset from start | 22 | 23 | 24 | 25 |
| --- | ---: | ---: | ---: | ---: |
| Guessed | 2 | 0 | 1 | 0 |
| True | 3 | 0 | 1 | 0 |

The proof reduces a hypothetical failure at any starting heap to finitely many local constraints on the values of its division options. Three consecutive agreements force all later ones, since the longest subtraction is three. The verifier uses 648 arithmetic progressions, each representing infinitely many starts, together with a direct check of the finite prefix.

A separate proof gives a polynomial-time algorithm for a heap written in binary. It uses $O((1+\log n)^2)$ distinct heap queries. An explicit starting triple on one arithmetic progression allows evaluation of each query in a window of bounded length. [Algorithm and complexity proof](algorithm/algorithm-notes.md) · [Python implementation](algorithm/grundy.py)

## Reproduce

With Lean 4.19.0, build the formalization and inspect the axiom declarations.

```sh
cd lean
sh check.sh
```

From the problem directory, run the independent checker with Python 3.9+ and the Z3 shared library. The positive control removes the proposed failure condition and checks that each system becomes satisfiable.

```sh
python3 checks/verify.py --positive-control
python3 checks/verify.py --emit 0
python3 algorithm/grundy.py 1000000000000000000
```

The last command returns `2`. The [formalization guide](lean/README.md) describes the build and the roles of the finite certificates and the general theorems.
