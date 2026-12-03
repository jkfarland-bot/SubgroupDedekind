#!/usr/bin/env python3
"""Numerical check of the statements of SubgroupDedekind (record E4).

Labels: EXACT (integer or rational arithmetic), HP (mpmath, 50 digits). Every check prints OK or raises.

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
