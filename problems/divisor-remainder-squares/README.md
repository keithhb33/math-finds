# Square values of a divisor-remainder sum

For positive integers $x$ and $y$, let $S(x,y)$ be the sum of the remainders $x\bmod d$ over all positive divisors $d$ of $y$. On October 18, 2026, Mathematics Stack Exchange user **pie** conjectured that every integer $x>13$ has a smaller positive $y$ for which $S(x,y)$ is a square greater than one.

**Result.** For every $x>13$ there is a $y$ with $1\le y<x$ giving **exactly 4 or 9**. On the entire domain $x\ge2$, the inputs admitting no square greater than one are exactly $2,3,4,5,6,13$.

| Material | What it contains |
| --- | --- |
| [Paper (PDF)](paper/divisor-remainder-squares.pdf) · [LaTeX](paper/divisor-remainder-squares.tex) | The proof, the three residual cases, and the exact exception list. |
| [Original question](original/question.md) · [Attribution](original/README.md) | The original forum post, its revision, license, and the two public comments. |
| [Lean theorems](lean/DivisorSquares.lean) · [Lean project](lean/) | The conjecture, the stronger two-value result, and the complete classification on the source domain. |
| [Prior-art search](prior-art.md) | Sources and queries checked on December 6, 2026, including the partial proof already in the original thread. |

The proof starts with **lulu**'s observation that any prime at least 5 dividing $x-4$ gives a witness. Choosing $y=8$ or $27$ handles the corresponding divisibility cases. Only $x=16,22,40$ remain, each with an explicit witness. The original question had zero posted answers at the time of the search. No earlier complete proof was located.

## Reproduce the verification

From this directory, with [Elan](https://lean-lang.org/install/) installed, run:

```sh
cd lean
lake build
```

The project pins Lean 4.19.0 and uses its bundled standard library. The declarations in the `DivisorSquares` namespace are `divisor_remainder_square` (the conjecture), `four_or_nine` (the strengthening), and `exact_range` (the exception set).

To rebuild the PDF with [Tectonic](https://tectonic-typesetting.github.io/), run `tectonic paper/divisor-remainder-squares.tex` from this directory.
