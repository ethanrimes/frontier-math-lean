"""Independently compute the least odd term of OEIS A401272."""

from itertools import accumulate

INDEX = 239
MAX_SUM = 119_921
MAX_EXCESS = 64


def abundance_table(limit):
    """Sum proper divisors by visiting every strict multiple of each divisor."""
    sums = [0] * (limit + 1)
    for divisor in range(1, limit // 2 + 1):
        for multiple in range(2 * divisor, limit + 1, divisor):
            sums[multiple] += divisor
    return [total > n for n, total in enumerate(sums)]


def first_terms():
    abundant = abundance_table(MAX_SUM)
    values = [n for n, ok in enumerate(abundant) if ok]
    prefix = [0, *accumulate(values[: INDEX + 1])]
    assert prefix[-1] == MAX_SUM
    mask = (1 << (MAX_EXCESS + 1)) - 1
    reachable = [1] + [0] * INDEX

    # Bit d in row k means that prefix[k] + d is attainable with k terms.
    # Appending v to k-1 terms raises their excess by v - values[k-1].
    # That difference is nonnegative for every feasible transition.
    for seen, v in enumerate(values, 1):
        if v > values[INDEX - 1] + MAX_EXCESS:
            break
        for k in range(min(seen, INDEX), 0, -1):
            shift = v - values[k - 1]
            if shift <= MAX_EXCESS:
                reachable[k] |= (reachable[k - 1] << shift) & mask

    terms = []
    for k in range(1, INDEX + 1):
        # A witness inside the window settles this minimum exactly. A larger
        # summand outside the scan already forces excess greater than the cap.
        possible = (prefix[k] + d for d in range(MAX_EXCESS + 1)
                    if reachable[k] & (1 << d))
        terms.append(next(total for total in possible if abundant[total]))
    return terms, prefix[-1]


if __name__ == "__main__":
    terms, lower = first_terms()
    odd_terms = [(i, value) for i, value in enumerate(terms, 1) if value % 2]
    assert odd_terms == [(239, 118_965)]
    assert terms[-1] < lower
    print(f"a(239) = {terms[-1]}; all 238 preceding terms are even.")
    print(f"At every later index, every feasible sum is at least {lower}.")
