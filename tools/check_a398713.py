"""Verify the A398713 witnesses using integer arithmetic and an elliptic-curve point count."""

from functools import cache
import json
from math import gcd, isqrt, prod
from pathlib import Path


CERTIFICATES = json.loads(
    (Path(__file__).resolve().parents[1] / "data/oeis-a398713-primality.json")
    .read_text()
)


@cache
def check_pratt(p):
    if p == 2:
        return
    certificate = CERTIFICATES["pratt"][str(p)]
    a = certificate["base"]
    factors = certificate["factors"]
    assert p - 1 == prod(q**e for q, e in factors)
    assert pow(a, p - 1, p) == 1
    for q, e in factors:
        assert 2 <= q < p and e > 0
        check_pratt(q)
        assert pow(a, (p - 1) // q, p) != 1


def point_add(n, a, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y + v) % n == 0:
            return None
        assert y == v
        slope = (3*x*x + a) * pow(2*y, -1, n) % n
    else:
        slope = (v - y) * pow(u - x, -1, n) % n
    X = (slope*slope - x - u) % n
    return X, (slope*(x - X) - y) % n


def point_mul(n, a, k, P):
    result = None
    for bit in bin(k)[2:]:
        result = point_add(n, a, result, result)
        if bit == "1":
            result = point_add(n, a, result, P)
    return result


def check_ecpp(p):
    chain = CERTIFICATES["ecpp"]
    for n, trace, cofactor, a, point in chain:
        assert p == n and n > 3 and gcd(n, 6) == 1 and cofactor > 0
        order = n + 1 - trace
        q, remainder = divmod(order, cofactor)
        assert remainder == 0 and 2 <= q < n
        assert q > 2*isqrt(n) + 1
        x, y = point
        assert 0 <= x < n and 0 <= y < n
        b = (y*y - x*x*x - a*x) % n
        assert gcd(4*a**3 + 27*b*b, n) == 1
        R = point_mul(n, a, cofactor, (x, y))
        assert R is not None
        assert point_mul(n, a, q, R) is None
        p = q
    check_pratt(p)


def check_witness(n, k, a, offset, check_prime):
    for b in range(a):
        adjustment, remainder = divmod(2*k*b, n)
        if remainder == 0:
            earlier = 2**(b + 1) + adjustment - 1
            if earlier > 2 and earlier % 2 == 1:
                assert pow(2, earlier - 1, earlier) != 1
    p = 2**(a + 1) + offset
    check_prime(p)
    assert p > 2
    m = 2**a * p
    sigma = (2**(a + 1) - 1) * (p + 1)
    tau = 2 * (a + 1)
    assert 2*(n*m + k) == n*sigma + k*tau
    print(f"({n}, {k}) has witness {m} = 2^{a} * (2^{a + 1} + {offset})")


if __name__ == "__main__":
    check_witness(8, 3, 104, 77, check_pratt)
    check_witness(5, 6, 390, 935, check_pratt)
    check_ecpp(2**391 + 935)
    check_witness(2, 1, 142, 141, check_pratt)
