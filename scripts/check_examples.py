"""Small independent tests of the mathematical conventions of Sections 1 and 14.

All computations use integer or rational arithmetic. These checks complement
the Lean proofs. Run with Python 3.9 or later and assertions enabled.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt, prod


@lru_cache(None)
def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def prime_exponents(n):
    for p in range(2, isqrt(n) + 1):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            yield k
    if n > 1:
        yield 1


def mobius(n):
    return prod(-1 if k == 1 else 0 for k in prime_exponents(n))


def divisor(j, n):
    return prod(comb(j + k - 1, k) for k in prime_exponents(n))


@lru_cache(None)
def shifts(j, d):
    if j == 1:
        return [(1, 1)]
    return [(v * r, mobius(v) * w)
            for b in divisors(d) for v in divisors(b) for r, w in shifts(j - 1, b)]


def check_shifts():
    cases = 0
    for j in range(1, 6):
        for d in range(1, 25):
            terms = shifts(j, d)
            assert len(terms) <= len(divisors(d)) ** (2 * (j - 1))
            assert all(d ** (j - 1) % r == 0 and abs(w) <= 1 for r, w in terms)
            for m in range(1, 41):
                total = sum(w * divisor(j, m // r) for r, w in terms if m % r == 0)
                assert divisor(j, d * m) == total
                cases += 1
    print(cases, "shifted divisor identities before collecting terms")


def check_classes():
    # Compare literal witnesses, modular inversion and the abbreviated unit test.
    distinct_lift = False
    for q in range(1, 42):
        units = {c for c in range(q) if gcd(c, q) == 1}
        for u in range(1, 6):
            paper, lean, fractions = set(), set(), set()
            for e in divisors(q):
                if e > u:
                    continue
                m = q // e
                for a in range(-u, u + 1):
                    if a == 0:
                        continue
                    for b in range(1, u + 1):
                        if gcd(a * b, m) == 1:
                            residue = a * pow(b, -1, m) % m
                            paper.update(c for c in range(residue, q, m) if c in units)
                            if e == 1:
                                fractions.add(residue)
                        if gcd(b, m) == 1:
                            lean.update(c for c in units if (b * c - a) % m == 0)
            assert paper == lean and paper
            assert {-1 % q, 1 % q} <= lean
            if q == 1:
                assert lean == {0}
            if q % 2 == 1 and q > 1 and u >= 2:
                assert (q + 1) // 2 in lean
            if len(divisors(q)) == 2 and q > u:
                assert lean == fractions
            distinct_lift |= bool(lean - fractions)
    assert distinct_lift
    print("Signed fractions, all unit lifts and the trivial modulus checked")


def check_discrepancies():
    for q in range(1, 26):
        for d in divisors(q):
            units = [c for c in range(q // d) if gcd(c, q // d) == 1]
            for n in range(1, 2 * q + 1):
                avg = Fraction(int(gcd(n, q) == d), len(units))
                gaps = [int((n - d * c) % q == 0) - avg for c in units]
                assert sum(gaps) == 0
                if d == q:
                    assert gaps == [0]
    # The interval (s,t] includes its right endpoint even when t is integral.
    for a in range(19):
        for b in range(a, 31):
            s, t = Fraction(a, 3), Fraction(b, 3)
            assert list(range(int(s) + 1, int(t) + 1)) == [n for n in range(11) if s < n <= t]
    print("Gcd classes, real endpoints and empty intervals checked")


def check_pairs():
    for t in (2, 3, 5, 6, 9):
        # Use a smaller multiple of t² to enumerate every pair explicitly.
        m = 2 * t**2
        labels = Counter(n % (t*t) for n in range(1, 4*m + 1))
        assert sum(k * (k - 1) for k in labels.values()) == 16*m*m // (t*t) - 4*m
        edges = [(r, s) for r in range(1, m + 1)
                 for s in range(r + m + 1, r + 2*m + 1) if (s - r) % t == 0]
        assert len(edges) == m*m // t
        assert all((s - r)**2 % (t*t) == 0 for r, s in edges)
        # Now use the actual exponents of the sharpness example.
        m = t**12
        assert (t*t) * (4*t**10) * (4*t**10 - 1) == 16*t**22 - 4*m
        x = m*m
        assert pow(t, 120) * x == x**6 and pow(t, 120) * x <= m**30
    print("Labels, counts and removal of the diagonal checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_pairs()
    check_classes()
    check_discrepancies()
    check_shifts()
