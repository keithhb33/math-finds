"""Regenerate SharpLarge.lean from the small collection of affine classes.

Z3 is used only to discard unnecessary premises. Lean checks the surviving
implications and specializes every premise to the mathematical recurrence.
"""

import argparse
from pathlib import Path
from certificate_classes import CertificateClass, Term
from verify import Solver

CLASSES = [
    (12, 0),
    (12, 6),
    (6, 2),
    (6, 4),
    (12, 1),
    (36, 5),
    (36, 17),
    (36, 29),
    (12, 9),
    (12, 3),
    (12, 7),
    (12, 11),
]

HEADER = """import Affine

/-! Generated finite certificates for twelve infinite arithmetic progressions.
The variables of each Boolean implication are instantiated with values of the
actual Grundy sequence or the guessed recurrence. Regenerate with generate_lean.py. -/

namespace IMark

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem seedA (k a b : Nat) (h₁ : 1 ≤ a) (h₂ : a ≤ 4) :
    gbv k a b 0 = 1 ∨ gbv k a b 0 = 2 ∨ gbv k a b 0 = 3 ∨ gbv k a b 0 = 4 := by
  have h : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases h with h|h|h|h <;> subst a <;> simp [gbv, guess_zero]

private theorem seedB (k a b : Nat) (h₁ : 1 ≤ b) (h₂ : b ≤ 3) :
    gbv k a b 2 = 1 ∨ gbv k a b 2 = 2 ∨ gbv k a b 2 = 3 := by
  have h : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases h with h|h|h <;> subst b <;> simp [gbv, guess_two]

private theorem decode (q p c k a b j : Nat) (ha : a < 8) (hb : b < 8)
    (hx : 6*k+j=p*q+c) (h : gbv k a b j = abv q p c) :
    guess k a b j = G (6*k+j) := by
  have v := congrArg BitVec.toNat h
  unfold gbv abv at v
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2^3=8 by decide,
    Nat.mod_eq_of_lt (guess_lt_eight _ _ _ _ ha hb),
    Nat.mod_eq_of_lt (G_lt_eight _)] at v
  simpa only [hx] using v
"""


def sym(x):
    return str(x) if isinstance(x, int) else x.symbol


def instantiate(x):
    if isinstance(x, int):
        return str(x)
    if x.kind == "g":
        return f"(abv q {x.p} {x.c})"
    if x.kind == "h":
        return f"(gbv k a b {x.c})"
    return f"(affineDivGuess q {x.p} {x.c} {x.d})"


def disj(v, options):
    return " ∨ ".join(f"{v} = {i}" for i in options)


def pred(z, fact, f):
    kind, v = fact
    if kind == "dom":
        return disj(f(v), z.dom[v])
    return f"{f(v)} = bmex " + " ".join(f(t) for t in z.rec[v])


def proof(z, v, kind):
    if kind == "rec":
        if v.kind == "h":
            return (
                f"guess_bv_rec q {z.s.slope} {z.s.const} k a b {v.c} hs "
                "ha₈ hb₈ (by decide) (by decide) (by decide)"
            )
        return f"affine_rec_loose q {v.p} {v.c} (by decide)"
    if v.kind == "h":
        return [
            "seedA k a b ha₁ ha₂",
            "by simp [gbv, guess_one]",
            "seedB k a b hb₁ hb₂",
        ][v.c]
    return (
        f"affine_domain_union q {v.p} {v.c} (by decide) "
        f'(fun x => {disj("x",z.dom[v])}) (by decide)'
    )


def emit(p, r, engine):
    z = CertificateClass(p, r).build()
    core = z.unsat_core(engine)
    assert core is not None
    core = sorted(core, key=lambda x: (x[0], x[1].symbol))
    args = {v for _, v in core}
    for tag, v in core:
        if tag == "rec":
            args.update(s for s in z.rec[v] if isinstance(s, Term))
    for j in (23, 24, 25):
        args.update((z.rows[j], z.g(z.s.offset(j))))
    args = sorted(args, key=sym)

    def conclusion(f):
        return " ∧ ".join(
            f"{f(z.rows[j])} = {f(z.g(z.s.offset(j)))}" for j in (23, 24, 25)
        )

    out = [
        f"private theorem circuit_{p}_{r} (" + " ".join(map(sym, args)) + " : BitVec 3)"
    ]
    out += ["    (" + f"h{i} : {pred(z,h,sym)}" + ")" for i, h in enumerate(core)]
    out += [
        "    : " + conclusion(sym) + " := by",
        "  simp only [bmex] at *",
        "  bv_decide",
        "",
    ]
    out += [
        f"theorem sharp_progression_{p}_{r} (q k a b : Nat) (hk : k = {p}*q+{648+r})",
        "    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :",
        "    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧",
        "    guess k a b 25 = G (6*k+25) := by",
        f"  have hs : 6*k = {z.s.slope}*q+{z.s.const} := by omega",
        "  have ha₈ : a < 8 := by omega",
        "  have hb₈ : b < 8 := by omega",
    ]
    for j in (23, 24, 25):
        out += [f"  have hpos{j} : 6*k+{j} = {z.s.slope}*q+{z.s.const+j} := by omega"]
    for i, (kind, v) in enumerate(core):
        out += [
            f"  have h{i} : {pred(z,(kind,v),instantiate)} :=",
            f"    {proof(z,v,kind)}",
        ]
    out += [f"  have equal := circuit_{p}_{r}"]
    for i in range(0, len(args), 5):
        out += ["    " + " ".join(map(instantiate, args[i : i + 5]))]
    for i in range(0, len(core), 16):
        out += ["    " + " ".join(f"h{t}" for t in range(i, min(i + 16, len(core))))]
    for j, proj in zip((23, 24, 25), ("1", "2.1", "2.2")):
        out += [
            f"  have out{j} := decode q {z.s.slope} {z.s.const+j} k a b {j} ha₈ hb₈ hpos{j} equal.{proj}"
        ]
    out += ["  exact ⟨out23,out24,out25⟩", ""]
    return "\n".join(out)


def dispatch():
    parts = [
        "theorem large_sharp_cert (k a b : Nat) (hk : 648 ≤ k)",
        "    (ha₁ : 1 ≤ a) (ha₂ : a ≤ 4) (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3) :",
        "    guess k a b 23 = G (6*k+23) ∧ guess k a b 24 = G (6*k+24) ∧",
        "    guess k a b 25 = G (6*k+25) := by",
    ]
    for p, r in CLASSES:
        parts += [
            f"  by_cases h{p}_{r} : (k-648)%{p}={r}",
            f"  · exact sharp_progression_{p}_{r} ((k-648)/{p}) k a b (by omega) ha₁ ha₂ hb₁ hb₂",
        ]
    parts += ["  omega", "", "end IMark", ""]
    return "\n".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?",
                        default=Path(__file__).resolve().parents[1] / "lean")
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    solver = Solver()
    modules = []
    for index in range(0, len(CLASSES), 3):
        module = f"SharpCases{1 + index // 3}"
        modules.append(module)
        proofs = "\n".join(
            emit(modulus, residue, solver) for modulus, residue in CLASSES[index : index + 3]
        )
        # A dependency chain also bounds peak memory in parallel Lake builds.
        header = HEADER if len(modules) == 1 else HEADER.replace(
            "import Affine", f"import {modules[-2]}", 1
        )
        (args.directory / f"{module}.lean").write_text(
            header + proofs + "\nend IMark\n"
        )
    imports = "\n".join(f"import {module}" for module in modules)
    target = args.directory / "SharpLarge.lean"
    target.write_text(imports + "\n\nnamespace IMark\n\n" + dispatch())
