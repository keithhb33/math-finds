"""Independent exact checks against Sharan--Straub, Lemma 3.4 and Eq. (21).

Usage: python checks/check_polynomials.py [maximum rank]. Requires SymPy.
All equality tests at a primitive m-th root use remainders modulo Phi_m.
The algorithm does not use any identity or gap decomposition from the note.
"""
import sys
from functools import cache
import sympy as sp

q = sp.symbols("q")
unit = sp.Poly(1, q, domain=sp.ZZ)
zero = unit * 0

@cache
def monomial(k):
    return sp.Poly.from_dict({(k,): 1}, q, domain=sp.ZZ)

@cache
def alpha_multivariate(weights):
    # A_d(q^w1,...,q^wd) has denominator prod_i (1-q^s_i),
    # where s_i=w1+...+wi (source, Lemma 3.5). Substitute this
    # denominator into Lemma 3.4 and clear fractions exactly in Z[q].
    if len(weights) < 2:
        return unit
    final_weight = weights[-1]
    total = sum(weights)
    first = (unit - monomial(total)) * alpha_multivariate(weights[:-1])
    combined = weights[:-2] + (weights[-2] + final_weight,)
    second = monomial(2 * final_weight) * (unit - monomial(total - final_weight)) * alpha_multivariate(combined)
    return (first - second).exquo(unit - monomial(final_weight))

@cache
def gaussian(n, j):
    if j == 0 or j == n:
        return unit
    return gaussian(n - 1, j - 1) + monomial(j) * gaussian(n - 1, j)

@cache
def cyclotomic(m):
    return sp.Poly(sp.cyclotomic_poly(m, q), q, domain=sp.ZZ)

def residue(p, m):
    # First reduce modulo q^m-1, a multiple of Phi_m. This keeps
    # high-degree long division small without changing the result.
    coeffs = [0] * m
    for (exp,), coeff in p.terms():
        coeffs[exp % m] += coeff
    short = sp.Poly.from_list(coeffs[::-1], q, domain=sp.ZZ)
    return short.rem(cyclotomic(m))

def run(limit):
    alpha, phi = [], []
    ntests = 0
    linear = sp.Poly(q+1, q, modulus=2)
    extra_alpha, extra_phi = [], []
    for k in range(limit + 1):
        alpha.append(alpha_multivariate((1,) * k))
        phi.append(sum((monomial(j) * gaussian(k, j) * alpha[j] * alpha[k-j] for j in range(k + 1)), zero))
        assert alpha[k].eval(-1) == (-1)**(k//2)
        assert phi[k].eval(-1) == (0 if k % 2 else (-2)**(k//2))
        if k % 2:
            assert phi[k].diff().eval(-1) == (-2)**(k//2)
        # Exact (q+1)-adic order after reducing the actual numerator modulo 2.
        binary = phi[k].set_modulus(2)
        exponent = 0
        while binary.rem(linear).is_zero:
            binary = binary.exquo(linear)
            exponent += 1
        assert exponent == (k+1)//2, (k, exponent)
        for m in range(2, max(4, k + 3)):
            a, b = divmod(k, m)
            sign = (-1)**(a*(m-1))
            av, fv = residue(alpha[k], m), residue(phi[k], m)
            assert av == sign * residue(alpha[b], m), (k, m, 'alpha')
            assert fv == sign * 2**a * residue(phi[b], m), (k, m, 'phi')
            if m <= k and av.is_zero:
                extra_alpha.append((k,m))
            if m <= k and fv.is_zero and (m != 2 or k % 2 == 0):
                extra_phi.append((k,m))
            ntests += 1
    print(f"all checks passed: k=0..{limit}, {ntests} (k,m) pairs, both numerators")
    print("odd-rank derivatives checked:", (limit + 1)//2)
    print("exact (q+1)-adic orders of phi modulo 2 checked:", limit+1)
    print("unpredicted denominator cyclotomic cancellations: alpha",extra_alpha,"phi",extra_phi)
    print("first few source polynomials:", [p.as_expr() for p in alpha[:4]])

if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 12)
