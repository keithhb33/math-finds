"""Finite certificate for restricted convergence in i-MARK({1,3},{2,3}).

Python 3.9+ and the system Z3 shared library. Run python3 verify.py.
The sharp bound is 23. All symbolic positions are affine functions of q >= 0.
A pair of coefficients identifies repeated uses of the same division follower.
"""

import argparse
import ctypes
import ctypes.util
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True, order=True)
class Position:
    slope: int
    const: int

    def offset(self, j):
        return Position(self.slope, self.const + j)

    def quotient(self, d):
        assert self.slope % d == 0
        return Position(self.slope // d, self.const // d)

    def residue(self, d):
        assert self.slope % d == 0
        return self.const % d

    @property
    def symbol(self):
        return f"g{self.slope}_{self.const}"


def bounds(pos):
    assert pos.const >= 18
    r = pos.residue(18)
    if r % 6 in (1, 5):
        return [0]
    if r % 6 == 2:
        return [1, 2]
    if r % 6 == 4 or r in (3, 15):
        return [1, 2, 3]
    if r % 6 == 0:
        return [1, 2, 3, 4]
    return [0, 1, 2, 3]


def mex(options):
    return next(i for i in range(5) if i not in options)


def true_values(nmax):
    g = [0]
    for n in range(1, nmax + 1):
        followers = [g[n - s] for s in (1, 3) if n >= s]
        followers += [g[n // d] for d in (2, 3) if n % d == 0]
        g.append(mex(followers))
    return g


def guessed_values(k, a, b, g, last):
    n = 6 * k
    row = [a, 0, b]
    for j in range(3, last + 1):
        divs = [g[(n + j) // d] for d in (2, 3) if (n + j) % d == 0]
        row.append(mex([row[j - 1], row[j - 3], *divs]))
    return row


def initial_range():
    g = true_values(6 * 647 + 25)
    worst = (-1, 0)
    for k in range(1, 648):
        n = 6 * k
        last = -1
        for a, b in product(range(1, 5), range(1, 4)):
            row = guessed_values(k, a, b, g, 25)
            assert row[23:] == g[n + 23 : n + 26], (k, a, b)
            last = max(last, *(i for i in range(26) if row[i] != g[n + i]), -1)
        worst = max(worst, (last + 1, n))
    return worst


def sharpness_witness():
    # Both components respect the degree bounds in the original paper.
    k, a, b, j = 23897, 2, 2, 22
    n = 6 * k
    g = true_values(n + j)
    row = guessed_values(k, a, b, g, j)
    assert (n, row[j], g[n + j]) == (143382, 2, 3)
    return n, row[j], g[n + j]


class Solver:
    def __init__(self):
        lib = ctypes.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")

        def bind(name, argtypes, result_type):
            method = getattr(lib, "Z3_" + name)
            method.argtypes, method.restype = argtypes, result_type
            return method

        ptr = ctypes.c_void_p
        self.mk_config = bind("mk_config", [], ptr)
        self.del_config = bind("del_config", [ptr], None)
        self.mk_context = bind("mk_context_rc", [ptr], ptr)
        self.del_context = bind("del_context", [ptr], None)
        self.eval = bind("eval_smtlib2_string", [ptr, ctypes.c_char_p], ctypes.c_char_p)

    def check(self, source):
        config = self.mk_config()
        ctx = self.mk_context(config)
        try:
            return self.eval(ctx, source.encode()).decode().strip()
        finally:
            self.del_context(ctx)
            self.del_config(config)


def bv(i):
    return "#b" + format(i, "03b")


class Certificate:
    def __init__(self, r):
        assert 0 <= r < 648
        self.r = r
        self.start = Position(3888, 3888 + 6 * r)
        self.domains = {}
        self.transitions = {}

    def variable(self, symbol, domain):
        if symbol in self.domains:
            assert self.domains[symbol] == domain
        self.domains[symbol] = domain
        return symbol

    def actual(self, pos):
        return self.variable(pos.symbol, bounds(pos))

    def div_values(self, pos):
        return [self.actual(pos.quotient(d)) for d in (2, 3) if pos.residue(d) == 0]

    def local_equation(self, pos):
        self.transitions[self.actual(pos)] = [
            self.actual(pos.offset(-1)),
            self.actual(pos.offset(-3)),
            *self.div_values(pos),
        ]

    def build(self):
        lo, hi = self.start.offset(3), self.start.offset(25)
        windows = [(lo, hi)]
        for _ in range(2):
            subwindows = set()
            for lo, hi in windows:
                for d in (2, 3):
                    left = lo.offset(d - 1).quotient(d).offset(-2)
                    right = hi.quotient(d)
                    subwindows.add((left, right))
            for lo, hi in subwindows:
                assert lo.slope == hi.slope
                for j in range(lo.const, hi.const + 1):
                    self.local_equation(Position(lo.slope, j))
            windows = subwindows
        for prefix in ("a", "b"):

            def label(j):
                return f"{prefix}{j}"

            self.variable(label(0), [1, 2, 3, 4])
            self.variable(label(1), [0])
            self.variable(label(2), [1, 2, 3])
            for j in range(3, 26):
                dest = self.variable(label(j), list(range(5)))
                self.transitions[dest] = [
                    label(j - 1),
                    label(j - 3),
                    *self.div_values(self.start.offset(j)),
                ]
        return self

    def smt(self, inequality=True):
        terms = ["(set-logic QF_BV)"]
        for s, domain in sorted(self.domains.items()):
            terms.append(f"(declare-const {s} (_ BitVec 3))")
            constraints = " ".join(f"(= {s} {bv(i)})" for i in domain)
            terms.append(f"(assert (or {constraints}))")
        for s, options in sorted(self.transitions.items()):
            term = bv(len(options))
            for i in reversed(range(len(options))):
                missing = " ".join(f"(distinct {v} {bv(i)})" for v in options)
                term = f"(ite (and {missing}) {bv(i)} {term})"
            terms.append(f"(assert (= {s} {term}))")
        if inequality:
            clauses = " ".join(f"(distinct a{i} b{i})" for i in (23, 24, 25))
            terms.append(f"(assert (or {clauses}))")
        terms.append("(check-sat)")
        return "\n".join(terms)


def main():
    if not __debug__:
        raise SystemExit("Run this checker with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--emit", type=int, metavar="R", help="emit the SMT-LIB instance for residue R"
    )
    parser.add_argument(
        "--positive-control",
        action="store_true",
        help="also verify satisfiability with the failure assertion removed",
    )
    args = parser.parse_args()
    if args.emit is not None:
        print(Certificate(args.emit).build().smt())
        return
    print("Finite initial range passed.", initial_range(), flush=True)
    print(
        "Offset 22 witness (start, guessed value, true value):",
        sharpness_witness(),
        flush=True,
    )
    solver = Solver()
    for r in range(648):
        cert = Certificate(r).build()
        assert solver.check(cert.smt()) == "unsat", r
        if args.positive_control:
            assert solver.check(cert.smt(inequality=False)) == "sat", r
    print("All 648 affine classes are UNSAT with the failure assertion.")
    if args.positive_control:
        print("All 648 positive controls are SAT.")


if __name__ == "__main__":
    main()
