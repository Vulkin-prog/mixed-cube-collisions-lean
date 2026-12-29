"""Small independent tests of the mathematical conventions of Sections 1, 6 and 14.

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


def check_product_cuts():
    # The conductor-3 character at q is induced, including the zeros at nonunits.
    # Check the factor order, independent gcd restriction and both endpoints.
    boxes = [range(3, 5), range(4, 7), range(5, 9)]
    triples = [(i, j, n) for i in boxes[0] for j in boxes[1] for n in boxes[2]]
    intervals = [(0, 192), (0, 60), (60, 60), (60, 120), (116, 95), (125, 192)]
    tests = 0
    exercised = False
    for q in (1, 3, 6, 9, 12, 15, 18, 30):
        phi = sum(gcd(i, q) == 1 for i in range(q))

        def chi(x):
            if q % 3 or gcd(x, q) != 1:
                return 0
            return 1 if x % 3 == 1 else -1

        # A finite set of signed representatives may have no eligible member.
        for targets in ([], [-6, 6], [-5, -2, 1, 2, 6, 23]):
            choices = [a for a in targets if gcd(q, a) == 1]
            for lo, hi in intervals:
                selected = [z for z in triples if lo < prod(z) <= hi]
                weights = [(-1)**z[0] * z[1] * (z[2] - 6) for z in selected]
                correction = sum(w * chi(prod(z)) for z, w in zip(selected, weights))
                original, projected = [0], [0]
                for a in choices:
                    plain = sum(w * (phi * ((prod(z)-a) % q == 0) - (gcd(prod(z), q) == 1))
                                for z, w in zip(selected, weights))
                    shifted = sum(w * (phi * ((prod(z)-a) % q == 0) - (gcd(prod(z), q) == 1)
                                       - chi(a) * prod(chi(v) for v in z))
                                  for z, w in zip(selected, weights))
                    assert plain - shifted == chi(a) * correction
                    original.append(abs(plain))
                    projected.append(abs(shifted))
                    exercised |= plain != shifted
                    tests += 1
                assert max(original) <= sum(projected) + abs(correction)
                if q == 1 or not choices or hi <= lo:
                    assert max(original) == 0
                for pos in range(3):
                    other = sorted({prod(z) // z[pos] for z in triples})
                    for d in other:
                        section = [i for i in boxes[pos] if lo < d*i <= hi]
                        if section:
                            assert section == list(range(min(section), max(section)+1))
                        first = sum(chi(i) for i in section)
                        second = sum((i % 3 == 1) - (i % 3 == 2) for i in section
                                     if gcd(i, q) == 1)
                        assert first == (second if q % 3 == 0 else 0)
    assert exercised
    print(tests, "product intervals and signed classes checked, including induced zeros")


def packing(t, b, signed):
    n = 12 if signed else 1
    H = 2*t*t*b
    M = 2*H
    low = -8*H if signed else 1
    period = 13*t*t
    active = n*H+H//2
    sparse = set()
    for block in range(n+1):
        for a in range(t*t):
            d = b if block==n else 2*b
            for i in range(t*d):
                for j in range(d):
                    x = block*H+a%t+t*i
                    y = block*H+a+t*t*j
                    sparse.add((x,y))
    brute = {(x,y) for x in range(active)
             for y in range(x//H*H,min(active,(x//H+1)*H)) if (x-y)%t==0}
    assert sparse==brute
    dense = {(x,y) for x in range(active,(n+1)*H) for y in range(active,(n+1)*H)}
    assert len(dense)*16 == M*M and sparse.isdisjoint(dense)
    cnt = Counter()
    for x,y in dense|sparse:
        r,s = low+x,low+3*H+y
        assert M < s-r <= 2*M
        assert abs(r)<=4*M and abs(s)<=4*M
        if not signed:
            assert 1<=r<=M and 1<=s<=4*M
        u = 13*(x%H)+x//H if x<active else 0
        v = 13*(y%(t*t))+y//H if y<active else 0
        assert ((s-r)*(v-u))%period==0
        if x<active:cnt[v%period]+=1
    assert len(cnt)==(n+1)*t*t
    assert len(sparse)==(4*n+1)*t**3*b**2
    assert Counter(cnt.values())==Counter({4*t*b*b:n*t*t,t*b*b:t*t})
    if signed:
        budget = 4*t*t
        lost = len(sparse)-sum(v for k,v in cnt.most_common(budget))
        assert Fraction(lost*t,M*M) == Fraction(33,16)>2
        # The constant block also has label zero, already among the most frequent.
        cnt[0]+=len(dense)
        assert len(dense)+len(sparse)-sum(v for k,v in cnt.most_common(budget))==lost
    return len(sparse),len(dense)

def check_arc_packing():
    runs = [packing(t,b,s) for t in range(1,9) for b in [1,2] for s in [False,True]]
    print('Exact enumeration of both boxes:',len(runs),'graphs,',sum(x for x,y in runs),'sparse edges,',sum(y for x,y in runs),'constant edges')
    print('Signed box: exact missed fraction in units of M²/t = 33/16 > 2')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_pairs()
    check_arc_packing()
    check_classes()
    check_discrepancies()
    check_product_cuts()
    check_shifts()
