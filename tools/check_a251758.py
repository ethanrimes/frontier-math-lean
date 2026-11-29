"""Reproduce the exact finite calculation for OEIS A251758."""

from fractions import Fraction
from math import prod

PRIME_BASIS = (11, 13, 17, 19, 23, 29, 31, 37)
CANDIDATE = prod(PRIME_BASIS)


def divisor_list(factors):
    """List the divisors of a given prime factorization in increasing order."""
    divisors = [1]
    for prime, exponent in factors:
        divisors = [
            divisor * prime**power
            for power in range(exponent + 1)
            for divisor in divisors
        ]
    return sorted(divisors)


def adjacent_sum(divisors):
    return sum(left * right for left, right in zip(divisors, divisors[1:]))


def compressed_patterns():
    """Generate every positive exponent vector with product below CANDIDATE."""

    def visit(product, exponents):
        yield product, exponents
        if len(exponents) == len(PRIME_BASIS):
            return
        prime = PRIME_BASIS[len(exponents)]
        product *= prime
        exponent = 1
        while product < CANDIDATE:
            yield from visit(product, (*exponents, exponent))
            product *= prime
            exponent += 1

    yield from visit(1, ())


def main():
    count = 0
    best = (Fraction(0), 1, ())
    for product, exponents in compressed_patterns():
        count += 1
        divisors = divisor_list(zip(PRIME_BASIS, exponents))
        total = adjacent_sum(divisors)
        if 9 * total > product**2:
            raise AssertionError((product, exponents, total))
        score = Fraction(total, product**2)
        if score > best[0]:
            best = (score, product, exponents)

    candidate_sum = adjacent_sum(divisor_list((p, 1) for p in PRIME_BASIS))
    assert count == 333
    assert CANDIDATE**2 // candidate_sum == 8
    print(f"Compressed exponent patterns checked: {count}")
    print(f"Largest normalized sum: {best[0]} at {best[1]} with exponents {best[2]}")
    print(f"Candidate: {CANDIDATE}; adjacent sum: {candidate_sum}; quotient: 8")


if __name__ == "__main__":
    main()
