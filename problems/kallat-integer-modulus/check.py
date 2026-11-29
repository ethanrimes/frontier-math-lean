"""Integer checks of the fixed-divisor formula for weighted permutations."""

from itertools import product
from math import gcd
from random import Random


def cycle_values(weights):
    values = [1]
    for m in range(len(weights)):
        term = 1
        total = 0
        for r in range(m + 1):
            total += term * weights[r] * values[m - r]
            term *= m - r
        values.append(total)
    return values


def radical(n):
    product = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            product *= p
            while n % p == 0:
                n //= p
        p += 1
    return product * n


def content(n, k):
    return n * k // radical(gcd(n, k))


def predicted(n, k):
    return content(n, k) * (2 if n % 4 == k % 4 == 0 and n + k > 8 else 1)


def sample_upper_bounds(limit):
    pairs = [(n, k) for n in range(1, limit // 2 + 1)
             for k in range(n, limit - n + 1)]
    bounds = dict.fromkeys(pairs, 0)
    rng = Random(398564)
    samples = [[rng.randrange(-100, 101) for _ in range(limit)] for _ in range(40)]
    for length in range(2, limit + 1):
        for weight in (1, 2):
            weights = [0] * limit
            weights[0], weights[length - 1] = 1, weight
            samples.append(weights)
    for weights in samples:
        a = cycle_values(weights)
        for n, k in pairs:
            bounds[n, k] = gcd(bounds[n, k], a[n+k] - a[n]*a[k])
    mismatches = [(n, k, q, predicted(n, k)) for (n, k), q in bounds.items()
                  if q != predicted(n, k)]
    assert not mismatches, mismatches[:10]
    return len(pairs), len(samples)


def exhaustive_extra_two(n, k):
    # D/content has integral coefficients by Kallat's Theorem 34. Its value
    # modulo two depends only on the parity of every coordinate.
    t = content(n, k)
    for w in product((0, 1), repeat=n+k):
        a = cycle_values(w)
        assert (a[n+k] - a[n]*a[k]) % (2*t) == 0


if __name__ == "__main__":
    count, samples = sample_upper_bounds(100)
    print(f"Matched the predicted upper bound for {count} pairs using {samples} assignments.")
    exhaustive_extra_two(4, 8)
    exhaustive_extra_two(8, 8)
    print("Exhausted all parity assignments for the extra factor at (4,8) and (8,8).")
