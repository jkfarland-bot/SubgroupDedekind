#!/usr/bin/env python3
"""Numerical check of the statements of SubgroupDedekind.

Labels: EXACT (integer or rational arithmetic), HP (mpmath, 50 digits). Every check prints OK or raises.
The E3.4 check is the factorization det M = sgn * prod over odd psi of B_{1,psi}/2 (maillet_factorization).
Set SKIP12=1 to skip the Gauss and Jacobi sum checks (the slow part).

Usage: python3 check/statements.py   (needs sympy and mpmath)
"""

from fractions import Fraction as Fr
from math import gcd, floor
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
ok = lambda s: print(f"OK  {s}", flush=True)
TOL = mp.mpf(10) ** -35

def v2(n):
    return (n & -n).bit_length() - 1

def dlog_table(p):
    g = sp.primitive_root(p)
    t, x = {}, 1
    for k in range(p - 1):
        t[x] = k
        x = x * g % p
    return t

def char(p, L, order, u):
    """chi(n) = exp(2 pi i u log(n)/order) as mpc, order | p-1."""
    def c(n):
        n %= p
        if n == 0:
            return mp.mpc(0)
        return mp.expjpi(2 * mp.mpf(u * L[n] % order) / order) if False else mp.expjpi(mp.mpf(2 * ((u * L[n] * (p - 1) // order) % (p - 1))) / (p - 1))
    return c

def gauss(p, c):
    return mp.fsum(c(n) * mp.expjpi(mp.mpf(2 * n) / p) for n in range(1, p))

def jacobi(p, c1, c2):
    return mp.fsum(c1(x) * c2(1 - x) for x in range(2, p))

# E3.1 telescoping: tau(chi)^{2^{a-1}} = tau(chi^{2^{a-1}}) * prod_{s=0}^{a-2} J(chi^{2^s},chi^{2^s})^{2^{a-2-s}}
import os
SKIP = os.environ.get('SKIP12')
cnt = 0
for p in ([] if SKIP else sp.primerange(17, 1400)):
    a = v2(p - 1)
    if a < 3:
        continue
    L = dlog_table(p)
    m = 2 ** a
    for u in [1, 3]:
        chi = lambda s, u=u: char(p, L, m, u * 2 ** s)   # chi^{2^s}, order 2^{a-s}
        lhs = gauss(p, chi(0)) ** (2 ** (a - 1))
        rhs = gauss(p, chi(a - 1))
        for s in range(a - 1):
            rhs *= jacobi(p, chi(s), chi(s)) ** (2 ** (a - 2 - s))
        assert abs(lhs - rhs) < TOL * abs(lhs), (p, a, u)
        # tau(Legendre)^2 = p for p = 1 mod 4
        assert abs(gauss(p, chi(a - 1)) ** 2 - p) < TOL * p
        cnt += 1
ok(f"E3.1 Gauss-sum telescoping and tau(Legendre)^2 = p, {cnt} cases [HP]")

# E3.2 tau(chi) * conj(tau(chi')) = chi'(-1) J(chi, conj chi') tau(chi conj chi'), chi conj chi' nontrivial
cnt = 0
for p in ([] if SKIP else sp.primerange(17, 600)):
    a = v2(p - 1)
    if a < 3:
        continue
    L = dlog_table(p)
    m = 2 ** a
    for u in range(1, m, 2):
        for w in range(1, m, 2):
            if u == w:
                continue
            c1 = char(p, L, m, u)
            c2 = char(p, L, m, w)
            c2b = char(p, L, m, -w % m)
            prod = char(p, L, m, (u - w) % m)
            lhs = gauss(p, c1) * mp.conj(gauss(p, c2))
            rhs = c2(-1) * jacobi(p, c1, c2b) * gauss(p, prod)
            assert abs(lhs - rhs) < TOL * p, (p, u, w)
            cnt += 1
ok(f"E3.2 cross-term identity, {cnt} cases [HP]")

# E3.3 Maillet determinants on S = {j mod n : j = 1 mod 4}
def maillet(n):
    S = [j for j in range(n) if j % 4 == 1]
    M = sp.Matrix([[sp.Rational((j * t) % n, n) - sp.Rational(1, 2) for j in S] for t in S])
    return M.det()
want = {4: sp.Rational(-1, 4), 8: sp.Rational(1, 8), 16: sp.Rational(-1, 16), 32: sp.Rational(-1, 32), 64: sp.Rational(-17, 64)}
for n, d in want.items():
    assert maillet(n) == d, (n, maillet(n))
ok("E3.3 Maillet determinants n = 4..64 [EXACT]")

# E3.4 group determinant: det M = prod over odd characters psi mod n of (1/2) B_{1,psi}?  We check in the
# form det M = prod_{psi in Psi} lambda_psi with lambda_psi = sum_{x in S} psi(x)(<x/n> - 1/2) over the characters
# psi of the group S (= (Z/n)^x / {+-1}, identified with odd characters), and compare lambda_psi with B_{1,psi}/2.
for n in [8, 16, 32, 64]:
    S = [j for j in range(n) if j % 4 == 1]
    # odd characters mod n = 2^a: (Z/n)^x = {+-1} x <5>; odd means psi(-1) = -1; psi(5) = exp(2 pi i k / (n/4))
    order5 = n // 4
    def logs(x):
        e = 0
        y = 1
        sgn = 1 if x % 4 == 1 else -1
        xx = x if sgn == 1 else (-x) % n
        while y != xx:
            y = y * 5 % n
            e += 1
        return sgn, e
    prod_l, prod_B = mp.mpc(1), mp.mpc(1)
    for k in range(order5):
        psi = lambda x, k=k: (lambda sg, e: sg * mp.expjpi(mp.mpf(2 * k * e) / order5))(*logs(x))
        lam = mp.fsum(psi(x) * (mp.mpf(x % n) / n - mp.mpf(1) / 2) for x in S)
        B1 = mp.fsum(psi(x) * x for x in range(1, n, 2)) / n
        assert abs(lam - B1 / 2) < TOL, (n, k)
        assert abs(B1) > mp.mpf(10) ** -10
        prod_l *= lam
    # det of the group matrix (<jt/n> - 1/2) equals product of eigen-sums lambda_psi up to the relabelling j -> j^{-1}
    d = maillet(n)
    # M[t][j] = f(t j) is the group matrix f(t j^{-1}) with columns permuted by j -> j^{-1};
    # its sign is (-1)^{(#S - #involutions)/2}, #S = n/4, involutions 1 and (for n/4 >= 2) one more.
    sgn = (-1) ** ((n // 4 - 2) // 2) if n // 4 >= 2 else 1
    assert abs(prod_l * sgn - mp.mpf(d.p) / d.q) < TOL, (n, prod_l, d)
ok("E3.4 det M = sgn(j -> j^-1) * prod over odd psi of B_{1,psi}/2 (sign +,-,-,- for n=8,16,32,64), each B_{1,psi} != 0 [HP]")

# E3.6 trigonometric decomposition of k^4, t^4, k^2 t^2
th = sp.symbols("theta", real=True)
k, t = sp.cos(th), sp.sin(th)
assert sp.simplify(k ** 4 - (sp.Rational(3, 8) + sp.cos(2 * th) / 2 + sp.cos(4 * th) / 8)) == 0
assert sp.simplify(t ** 4 - (sp.Rational(3, 8) - sp.cos(2 * th) / 2 + sp.cos(4 * th) / 8)) == 0
assert sp.simplify(k ** 2 * t ** 2 - (sp.Rational(1, 8) - sp.cos(4 * th) / 8)) == 0
ok("E3.6 k^4, t^4, k^2t^2 in cos 2theta, cos 4theta [EXACT]")

# ---------------------------------------------------------------- E4
def dedekind(h, k):
    s = Fr(0)
    for a in range(1, k):
        x = Fr(a, k)
        y = Fr(h * a % k, k)
        if y != 0:
            s += (x - Fr(1, 2)) * (y - Fr(1, 2))
    return s

# E4.1 parity-split orthogonality, exact via indices: for odd-order H of index m,
# (2/m) sum_{j odd mod m} zeta_m^{j*ind(c)} = 1 if c in H, -1 if c in -H, 0 otherwise.
cnt = 0
for p in sp.primerange(3, 300):
    L = dlog_table(p)
    for d in sp.divisors(p - 1):
        if d % 2 == 0:
            continue
        m = (p - 1) // d
        for c in range(1, p):
            i = L[c] % m          # c in H iff i == 0
            # sum_{j odd} zeta_m^{j i} = zeta^i * sum_{l < m/2} zeta^{2 l i}
            if (2 * i) % m == 0:
                val = (m // 2) * (1 if i == 0 else -1)
            else:
                val = 0
            inH = (L[c] % m == 0)
            inmH = (L[(-c) % p] % m == 0)
            assert Fr(2 * val, m) == (1 if inH else 0) - (1 if inmH else 0), (p, d, c)
            cnt += 1
ok(f"E4.1 parity-split orthogonality, {cnt} cases p<300 [EXACT]")

# E4.2 sum_{a=1}^{p-1} cot(pi a/p) cot(pi a h/p) = 4 p s(h,p)  (also for any modulus k, gcd(h,k)=1)
cnt = 0
for kk in range(3, 160):
    for h in range(1, kk):
        if gcd(h, kk) != 1:
            continue
        lhs = mp.fsum(mp.cot(mp.pi * a / kk) * mp.cot(mp.pi * a * h / kk) for a in range(1, kk))
        s = dedekind(h, kk)
        assert abs(lhs - 4 * kk * mp.mpf(s.numerator) / s.denominator) < TOL * kk, (kk, h)
        cnt += 1
ok(f"E4.2 cotangent identity, all k<160, gcd(h,k)=1, {cnt} cases [HP]")

# E4.3 N(H_3, p) = 12 sum_{h in H_3} s(h,p) - p = -1 for p = 1 mod 6
for p in sp.primerange(7, 1500):
    if p % 6 != 1:
        continue
    H = [h for h in range(1, p) if pow(h, 3, p) == 1]
    N = 12 * sum(dedekind(h, p) for h in H) - p
    assert N == -1, (p, N)
ok("E4.3 N(H_3,p) = -1 for all p = 1 mod 6, p<1500 [EXACT]")
# maillet_dets in the Lean form: natural order t -> 4t + 1, entries <(4t+1)(4j+1)/n> - 1/2
want = {4: Fr(-1, 4), 8: Fr(1, 8), 16: Fr(-1, 16), 32: Fr(-1, 32), 64: Fr(-17, 64)}
for n, d in want.items():
    k = n // 4
    M = sp.Matrix(k, k, lambda t, j: sp.Rational(((4 * t + 1) * (4 * j + 1)) % n, n) - sp.Rational(1, 2))
    assert sp.Rational(d.numerator, d.denominator) == M.det()
ok("maillet_dets, natural order [EXACT]")
# dedekindSum_order_three: k | h^2 + h + 1  =>  s(h,k) = (k-1)/(12k), every k < 300
cnt = 0
for k in range(1, 300):
    for h in range(k):
        if (h * h + h + 1) % k == 0:
            assert dedekind(h, k) == Fr(k - 1, 12 * k); cnt += 1
ok(f"dedekindSum_order_three, {cnt} cases [EXACT]")
# dedekindSum_one
for k in range(1, 300):
    assert dedekind(1, k) == Fr((k - 1) * (k - 2), 12 * k)
ok("dedekindSum_one, k < 300 [EXACT]")
# parity_split in the root form, n < 40, all i mod 2n
for n in range(1, 40):
    for i in range(-2 * n, 4 * n):
        v = mp.fsum(mp.expjpi(mp.mpf(2 * (2 * l + 1) * i) / (2 * n)) for l in range(n)) / n
        want = (1 if i % (2 * n) == 0 else 0) - (1 if (i - n) % (2 * n) == 0 else 0)
        assert abs(v - want) < TOL
ok("parity_split, n < 40 [HP]")
for n in range(0, 30):
    for d in range(1, 30, 2):
        assert (2 * n * d // 2) % (2 * n) == n % (2 * n) if n else True
ok("index_neg_one [EXACT]")
print("ALL SubgroupDedekind CHECKS PASSED", flush=True)
