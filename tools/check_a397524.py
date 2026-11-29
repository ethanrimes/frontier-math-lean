"""Exact decimal-block verification of an infinite family for OEIS A397524."""

from math import factorial, prod
from itertools import product
import sys

COEFFICIENTS = (94, -1951, -1389, -855)
GROWTH = (2088, 225, 144)
INITIAL = (11820, 1278, 841)  # Exponents at t=5.


def digit_sum(n):
    assert n >= 0
    return sum(map(int, str(n)))


def terms(power):
    """Return nonzero terms in increasing exponent order."""
    result = []
    for ijk in product(range(power + 1), repeat=3):
        rest = power - sum(ijk)
        if rest < 0:
            continue
        powers = (*ijk, rest)
        coefficient = factorial(power) // prod(map(factorial, powers))
        coefficient *= prod(a**e for a, e in zip(COEFFICIENTS, powers))
        result.append((
            sum(g*e for g, e in zip(GROWTH, ijk)),
            sum(b*e for b, e in zip(INITIAL, ijk)),
            coefficient, ijk))
    return sorted(result)


def certificate(power):
    """Return top coefficient and quotient, then block data from low to high."""
    q = 3**power
    assert (10**9 - 1) % q == 0
    ts = terms(power)
    # Ordinary base expansion of the signed numerator.
    c, borrow = [], [0]
    for _, _, coefficient, _ in ts:
        c.append(coefficient - borrow[-1])
        borrow.append(int(c[-1] < 0))
    assert borrow[-1] == 0
    top, r = divmod(c[-1], q)
    b = []
    for i in range(len(ts)-2, -1, -1):
        rate = ts[i+1][0] - ts[i][0]
        initial_gap = ts[i+1][1] - ts[i][1]
        assert rate > 0 and rate % 9 == 0 and initial_gap >= 27
        phase = 27 + initial_gap % 9
        copies = (initial_gap-phase)//9
        high = r + borrow[i+1]
        tail, r = divmod(high*10**phase + c[i], q)
        low = r + borrow[i]
        repeat, remainder = divmod(high * (10**9-1), q)
        assert remainder == 0
        assert 0 <= tail < 10**phase and 0 <= repeat < 10**9
        assert q*tail + low == high*10**phase + ts[i][2]
        b.append((ts[i][2], ts[i][3], high, low, phase, copies, rate//9, repeat, tail))
    assert r == 0
    return ts[-1][2], ts[-1][3], top, b[::-1]


def check(power):
    _, _, top, blocks = certificate(power)
    initial, slope = digit_sum(top), 0
    for _, _, _, _, _, copies, rate, repeated, tail in blocks:
        weight = digit_sum(repeated)
        initial += digit_sum(tail) + copies*weight
        slope += rate*weight
    assert (initial, slope) == (158167, 27945)
    print(f"power {power}: {len(blocks)} quotient blocks, digit sum {initial} + {slope}*(t-5)")


def candidate(t):
    numerator = COEFFICIENTS[3] + sum(
        c*10**(a+b*(t-5)) for c, a, b in zip(COEFFICIENTS, INITIAL, GROWTH))
    k, r = divmod(numerator, 3)
    assert k > 0 and r == 0 and k % 10 == 5
    return k


if __name__ == "__main__":
    sys.set_int_max_str_digits(0)
    for power in (2, 3, 4):
        check(power)
    for t in (5, 6):
        k = candidate(t)
        assert [digit_sum(k**power) for power in (2, 3, 4)] == [27945*t+18442]*3
