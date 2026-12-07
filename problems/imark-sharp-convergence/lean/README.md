# Lean formalization

Use Lean 4.19.0 and its bundled CaDiCaL solver. Run `sh check.sh` from this directory. The script builds the proof modules in order to limit peak memory and then prints the axioms of the public theorems.

| Theorem | Statement |
| --- | --- |
| `IMark.uniformCutoff_iff` | Agreement for every permitted seed at every offset from c onward holds exactly when c ≥ 23. |
| `IMark.restricted_convergence` | The 26-step bound proposed by Nivasch and Rubinstein holds for all positive starting multiples of six. |
| `IMark.Witness.failure_at_22` | At offset 22 from heap 143382, the specified guess has value 2 and the actual position has value 3. |
| `IMark.anchored_correct` | The evaluator based on an explicit starting triple computes the true Grundy value on every heap. |

`Game.lean` defines the game and proves restrictions on values by residue class. `Guess.lean` defines the authors’ guessed sequence. `Small.lean` and its supporting modules cover every seed in the finite prefix. The four `SharpCases` modules cover the infinite tail in twelve arithmetic progressions. `Affine.lean` connects their finite bit-vector statements to the game at arbitrary heap sizes. `Persistence.lean` extends three consecutive equalities to every later offset.

The infinite-tail proof uses Lean 4.19's standard `bv_decide` tactic. CaDiCaL supplies LRAT unsatisfiability certificates and Lean checks them. This version runs the verified certificate checker using compiled reduction, reflected by `Lean.ofReduceBool` in the axiom report. The finite-prefix proof uses kernel reduction. The written proof of the algorithm's polynomial bit complexity is in the manuscript.

The committed Lean source suffices for the build. The optional generator and the independent 648-class verifier live in [checks](../checks). To regenerate the four case files and their dispatcher into a temporary directory with Python and Z3, run the following from this directory.

```sh
python3 ../checks/generate_lean.py /tmp/imark-generated
```
