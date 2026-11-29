"""Exhaust all order-five invariant candidates for 32 blocks on 27 points.

Points 0..24 form five cyclic groups of five; points 25 and 26 are fixed.
The search compares actual unordered point pairs in all developed blocks.
Run this file with Python 3.10 or later. No third-party modules are used.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, product


GROUPS = range(5)
FIXED = (25, 26)
PAIRS = tuple(combinations(GROUPS, 2))
PAIR_BIT = {pair: 1 << index for index, pair in enumerate(combinations(range(27), 2))}
SHAPES = tuple(shape for shape in product(range(2), range(2), range(3), range(3), range(3))
               if sum(shape) == 5)


def pair_mask(block):
    return sum(PAIR_BIT[pair] for pair in combinations(sorted(block), 2))


def translate(point, shift):
    if point in FIXED:
        return point
    group, coordinate = divmod(point, 5)
    return 5 * group + (coordinate + shift) % 5


def orbit_mask(base):
    """Return zero if any pair occurs twice among the five translates."""
    used = 0
    for shift in GROUPS:
        block = tuple(translate(point, shift) for point in base)
        mask = pair_mask(block)
        if mask & used:
            return 0
        used |= mask
    return used


def masks_for_shape(shape, fixed=()):
    """One singleton coordinate may be zero: rotating the base preserves its orbit."""
    anchor = shape.index(1)
    choices = [((0,),) if i == anchor else tuple(combinations(GROUPS, count))
               for i, count in enumerate(shape)]
    for coordinates in product(*choices):
        base = tuple(5 * group + x for group in GROUPS for x in coordinates[group]) + fixed
        mask = orbit_mask(base)
        if mask:
            yield mask


@cache
def ordinary_masks(shape):
    return tuple(masks_for_shape(shape))


def candidates_by_omission():
    """Enumerate unordered ordinary shapes by columns, allowing repeated shapes."""
    by_omission = {(i, j): [] for i in GROUPS for j in GROUPS}
    for shapes in combinations_with_replacement(SHAPES, 4):
        rows = tuple(tuple(shape[group] for shape in shapes) for group in GROUPS)
        if any(row.count(2) > 2 for row in rows):
            continue
        # Each row sum must reach six when the two fixed-point block orbits
        # and the fixed whole-group blocks (groups 0 and 1) are included.
        omissions = tuple(sum(row) + int(group < 2) + 2 - 6
                          for group, row in enumerate(rows))
        if min(omissions) < 0 or sum(omissions) != 2:
            continue
        omitted = tuple(i for i in GROUPS for _ in range(omissions[i]))
        if any(sum(shape[i] * shape[j] for shape in shapes)
               + sum(miss not in (i, j) for miss in omitted) > 5
               for i, j in PAIRS):
            continue
        # Keep the fixed vertices labelled, including both orders of distinct omissions.
        by_omission[omitted].append(shapes)
        if omitted[0] != omitted[1]:
            by_omission[omitted[::-1]].append(shapes)
    return by_omission


def compatible(choices, used):
    if not choices:
        return True
    first, *remaining = choices
    return any(compatible(remaining, used | mask) for mask in first if not mask & used)


def search():
    fixed_blocks = pair_mask(range(5)) | pair_mask(range(5, 10))
    shape_count = phase_count = solutions = 0
    for (first_miss, second_miss), patterns in candidates_by_omission().items():
        if not patterns:
            continue
        # Independently choose each point-orbit's origin so the four points
        # in the first base block have coordinate zero.
        first = tuple(5 * i for i in GROUPS if i != first_miss) + (FIXED[0],)
        first_mask = orbit_mask(first)
        assert first_mask and not (first_mask & fixed_blocks)
        used = fixed_blocks | first_mask
        second_shape = tuple(int(i != second_miss) for i in GROUPS)
        second_masks = [m for m in masks_for_shape(second_shape, (FIXED[1],)) if not m & used]
        for shapes in patterns:
            shape_count += 1
            for second in second_masks:
                phase_count += 1
                initial = used | second
                choices = [[m for m in ordinary_masks(shape) if not m & initial]
                           for shape in shapes]
                choices.sort(key=len)
                if compatible(choices, initial):
                    solutions += 1
    return shape_count, phase_count, solutions


if __name__ == "__main__":
    shapes, phases, found = search()
    print(f"{shapes} labelled occupancy patterns; {phases} compatible fixed-block phase cases; "
          f"{found} cases with a complete lift.")
    if (shapes, phases) != (28, 1680):
        raise SystemExit("Unexpected intermediate counts; inspect the enumeration.")
    if found:
        raise SystemExit("An order-five invariant packing survived.")
