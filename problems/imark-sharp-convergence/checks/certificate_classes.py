"""Build the local constraints used by the generated Lean proof.

The residue classes and the starting offset 648 are fixed in generate_lean.py.
Each symbolic position represents slope*q + const for an arbitrary q >= 0.
A quotient with undetermined divisibility is deliberately left unconstrained.
Lean later instantiates it with the actual division follower, or the sentinel.
"""

from dataclasses import dataclass
from math import gcd

from verify import Position, bounds, bv


@dataclass(frozen=True)
class Term:
    """g is an actual value, h a guessed value, and f an unresolved division."""

    kind: str
    p: int
    c: int
    d: int = 0

    @property
    def symbol(self):
        return f"{self.kind}{self.p}_{self.c}_{self.d}"


def range_on_class(position):
    period = 18 // gcd(18, position.slope)
    values = set()
    for q in range(period):
        residue = (position.slope * q + position.const) % 18
        values.update(bounds(Position(0, 18 + residue)))
    return sorted(values)


class CertificateClass:
    def __init__(self, modulus, residue):
        self.p = modulus
        self.s = Position(6 * modulus, 6 * (648 + residue))
        self.dom = {}
        self.rec = {}
        self.loose = set()
        self.rows = []

    def g(self, position):
        term = Term("g", position.slope, position.const)
        self.dom[term] = range_on_class(position)
        return term

    def division(self, position, divisor):
        if position.slope % divisor == 0:
            if position.const % divisor == 0:
                return self.g(position.quotient(divisor))
            return 5
        term = Term("f", position.slope, position.const, divisor)
        self.loose.add(term)
        return term

    def actual_equation(self, position):
        # Keep repeated occurrences of the same game position identical.
        operands = (
            self.g(position.offset(-1)),
            self.g(position.offset(-3)),
            self.division(position, 2),
            self.division(position, 3),
        )
        self.rec[self.g(position)] = operands

    def build(self):
        windows = [(self.s.offset(3), self.s.offset(28))]
        for _ in range(2):
            children = set()
            for left, right in windows:
                for divisor in (2, 3):
                    if left.slope % divisor:
                        continue
                    first = left.offset(divisor - 1).quotient(divisor).offset(-2)
                    children.add((first, right.quotient(divisor)))
            for left, right in sorted(children):
                for c in range(left.const, right.const + 1):
                    self.actual_equation(Position(left.slope, c))
            windows = children

        for j in range(29):
            term = Term("h", self.p, j)
            self.rows.append(term)
            if j < 3:
                self.dom[term] = ([1, 2, 3, 4], [0], [1, 2, 3])[j]
            position = self.s.offset(j)
            self.g(position)
            if j >= 3:
                self.actual_equation(position)
                self.rec[term] = (
                    self.rows[j - 1],
                    self.rows[j - 3],
                    self.division(position, 2),
                    self.division(position, 3),
                )
        return self

    def smt_parts(self):
        def symbol(term):
            return term.symbol if isinstance(term, Term) else bv(term)

        variables = set(self.dom) | set(self.rec) | self.loose
        declarations = [
            f"(declare-const {symbol(term)} (_ BitVec 3))"
            for term in sorted(variables, key=symbol)
        ]
        premises = []
        for term, values in self.dom.items():
            options = " ".join(f"(= {symbol(term)} {bv(i)})" for i in values)
            premises.append((("dom", term), f"(or {options})"))
        for term, operands in self.rec.items():
            expression = bv(4)
            for i in reversed(range(4)):
                absent = " ".join(f"(distinct {symbol(x)} {bv(i)})" for x in operands)
                expression = f"(ite (and {absent}) {bv(i)} {expression})"
            premises.append((("rec", term), f"(= {symbol(term)} {expression})"))
        differences = [
            f"(distinct {symbol(self.rows[j])} {symbol(self.g(self.s.offset(j)))})"
            for j in (23, 24, 25)
        ]
        return declarations, premises, "(or " + " ".join(differences) + ")"

    def unsat_core(self, solver):
        """Select premises for Lean. The Z3 result itself is never a Lean axiom."""
        declarations, premises, differences = self.smt_parts()
        lines = ["(set-option :produce-unsat-cores true)", *declarations]
        lines.extend(
            f"(assert (! {term} :named p{i}))" for i, (_, term) in enumerate(premises)
        )
        lines.extend([f"(assert {differences})", "(check-sat)"])
        query = "\n".join(lines)
        if solver.check(query) != "unsat":
            raise ValueError(f"Could not certify the class starting at {self.s}")
        output = solver.check(query + "\n(get-unsat-core)")
        labels = output.splitlines()[-1].strip("()").split()
        return [premises[int(label[1:])][0] for label in labels]
