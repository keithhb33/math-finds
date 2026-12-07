# Metric dimension of rising sun graphs

**Corrected Theorem 2.** For every integer $n \ge 3$, the rising sun on a cycle of length $n$ has metric dimension **2**. Ali, Rahim and Ali (2014) gave the value 3 for odd cycle lengths. At $n=3$, the two endpoints of the cycle edge without an added vertex distinguish all five vertices. The five distance profiles are (0, 1), (1, 1), (1, 0), (1, 2), and (2, 1).

| Material | Contents |
| --- | --- |
| [Correction (PDF)](correction/correction.pdf) · [LaTeX source](correction/correction.tex) | An independent correction note with the five-vertex example, the gap on p. 119, and a proof for every cycle length. |
| [Original paper (PDF)](original/ali-rahim-ali-2014.pdf) · [Source and license](original/README.md) | The unmodified article from *Journal of Combinatorial Mathematics and Combinatorial Computing* 91 (2014), 115–121. |
| [Lean project](lean/) | Graph definition, shortest-path distances, and machine-checked proofs in Lean 4.19.0. |

The written correction credits the original paper's Theorem 3 for the construction that resolves the odd case. The note concerns the rising sun family in Theorem 2.

## Check the proofs

With [Elan](https://lean-lang.org/install/) installed, run these commands from this directory. The project uses Lean's bundled libraries.

```sh
cd lean
lake build
```

The theorem `published_odd_claim_is_false` in [RisingSun.lean](lean/MathClaims/RisingSun.lean) proves the refutation at cycle length three. The theorem `all_sizes_dimension_two` in [AllSizes.lean](lean/MathClaims/AllSizes.lean) proves the corrected classification for every cycle length at least three.

To rebuild the PDF, run `pdflatex correction.tex` twice from `correction/`.
