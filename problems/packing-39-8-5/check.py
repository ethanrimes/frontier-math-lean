"""Verify the 70-block certificate and reproduce the necessary orbit counts."""

from collections import Counter
from itertools import combinations
from math import comb, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def read_blocks(path):
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()]


def check_packing(blocks, size):
    assert len(blocks) == size and len(set(map(frozenset, blocks))) == size
    assert all(len(block) == len(set(block)) == 5 for block in blocks)
    assert all(0 <= point < 39 for block in blocks for point in block)
    pairs = Counter(tuple(sorted(pair)) for block in blocks
                    for pair in combinations(block, 2))
    assert len(pairs) == 10 * size and all(count == 1 for count in pairs.values())


def rotate(point, steps):
    if point < 9:
        return point
    orbit, phase = divmod(point - 9, 3)
    return 9 + 3 * orbit + (phase + steps) % 3


def check_cyclic_development(blocks):
    stable = blocks[:10]
    reps = blocks[10::3]
    assert len(reps) == 20
    assert all({rotate(point, 1) for point in block} == set(block) for block in stable)
    developed = [tuple(sorted(rotate(point, i) for point in block))
                 for block in reps for i in range(3)]
    assert blocks[10:] == developed
    replication = Counter(point for block in blocks for point in block)
    assert all(replication[point] == (8 if point == 8 else 9) for point in range(39))


def prime_order_survivors():
    for prime in range(5, 40):
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        for fixed in range(1, 39):
            if (39 - fixed) % prime or (fixed - 3) % 4:
                continue
            ordinary = (fixed - 3) // 4
            for leave in range(7):
                if (6 - leave) % prime:
                    continue
                for special in range(9):
                    if (8 - special) % prime or fixed != 1 + leave + 4 * special:
                        continue
                    fixed_incidences = special + (fixed - 1) * ordinary
                    moving_incidences = 9 * fixed - 1 - fixed_incidences
                    if fixed_incidences % 5 == 0 and moving_incidences <= 70:
                        yield (prime, fixed, leave, special)


def order_three_survivors():
    for fixed in range(3, 39, 3):
        # At f=3 an ordinary fixed point cannot have two fixed leave neighbors.
        if fixed == 3:
            continue
        for leave in (0, 6):
            if leave > fixed - 1:
                continue
            covered_fixed_pairs = comb(fixed, 2) - (fixed - 1) - leave // 2
            for pointwise in range(71):
                if fixed == 6 and pointwise != 0:
                    continue
                mixed = covered_fixed_pairs - 10 * pointwise
                if not 0 <= mixed <= (39 - fixed) // 3:
                    continue
                if (70 - pointwise - mixed) % 3:
                    continue
                if 9 * fixed - 71 > 4 * pointwise + mixed:
                    continue
                # If f=9 and L=6, the two pointwise blocks would need
                # to share the special point, which has only two covered
                # fixed pairs in this case.
                if (fixed, leave, pointwise) == (9, 6, 2):
                    continue
                yield (fixed, leave, pointwise, mixed)


def main():
    witness = read_blocks(HERE / "packing-70.txt")
    check_packing(witness, 70)
    check_cyclic_development(witness)
    check_packing(read_blocks(HERE.parents[1] / "data" / "packing-39-69.txt"), 69)
    assert list(prime_order_survivors()) == []
    order_three = list(order_three_survivors())
    assert order_three == [(6, 0, 0, 10), (9, 0, 2, 8)]
    print("Verified the 70-block order-three packing and the published 69-block seed.")
    print("Order-three (fixed points, fixed special leave, pointwise, mixed):", order_three)


if __name__ == "__main__":
    main()
