"""Verify the bounded prime-interval inequalities for Wilson's ratio conjecture."""

from bisect import bisect_right
from math import isqrt

DUSART_THRESHOLD = 396_738
SIEVE_LIMIT = 800_000
SCALE = 10**18
EXTRA_PRIMES = {(7, 11): 37, (23, 29): 79, (113, 127): 281}


def primes_up_to(limit):
    """Return every prime at most limit using the sieve of Eratosthenes."""
    candidates = bytearray(b"\x01") * (limit + 1)
    candidates[0:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if candidates[prime]:
            start = prime**2
            count = (limit - start) // prime + 1
            candidates[start : limit + 1 : prime] = bytes(count)
    return [value for value, is_prime in enumerate(candidates) if is_prime]


def main():
    primes = primes_up_to(SIEVE_LIMIT)
    assert 2 * primes[bisect_right(primes, DUSART_THRESHOLD)] <= SIEVE_LIMIT

    # Each term is rounded down after scaling. A strict inequality using
    # these integers proves the same inequality for the exact rationals.
    adjacent_prefix = [0]
    for left, right in zip(primes, primes[1:]):
        adjacent_prefix.append(adjacent_prefix[-1] + SCALE // (left * right))

    checked = 0
    needed_extra = set()
    for index, (previous, first) in enumerate(zip(primes, primes[1:]), 1):
        if previous >= DUSART_THRESHOLD:
            break

        def scaled_lower_bound(endpoint):
            last = bisect_right(primes, endpoint) - 1
            return SCALE // first + adjacent_prefix[last] - adjacent_prefix[index]

        target_denominator = previous + 2
        lower = scaled_lower_bound(2 * first)
        if lower * target_denominator <= SCALE:
            pair = (previous, first)
            needed_extra.add(pair)
            lower = scaled_lower_bound(EXTRA_PRIMES[pair])
        assert lower * target_denominator > SCALE, (previous, first)
        checked += 1

    assert needed_extra == EXTRA_PRIMES.keys()
    print(f"Verified {checked} consecutive prime pairs.")
    for pair, endpoint in EXTRA_PRIMES.items():
        print(f"Extended {pair} through prime {endpoint}.")


if __name__ == "__main__":
    main()
