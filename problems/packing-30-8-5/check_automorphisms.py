"""Exhaust order-five and order-seven actions on a putative 5-GDD of type 2^15."""
from collections import Counter
from itertools import combinations, permutations


def orbit_rows(prime):
    """Number points in consecutive prime-cycles, followed by any fixed points."""
    moved = 30 // prime * prime
    shifts = [[(x // prime * prime + (x + k) % prime if x < moved else x)
               for x in range(30)] for k in range(prime)]
    edges = {}
    for x, y in combinations(range(30), 2):
        if (x < moved and y - x == prime and x // (2*prime) == y // (2*prime)) or x >= moved:
            continue
        edges[x, y] = min(tuple(sorted((s[x], s[y]))) for s in shifts)
    numbers = {v: i for i, v in enumerate(sorted(set(edges.values())))}
    rows = []
    for block in combinations(range(30), 5):
        if any(tuple(sorted(s[x] for x in block)) < block for s in shifts[1:]):
            continue
        pairs = [edges.get(e) for e in combinations(block, 2)]
        if None in pairs or len(set(pairs)) != 10:
            continue
        rows.append((block, sum(1 << numbers[v] for v in pairs)))
    return rows, numbers


def exact_cover(rows, ncols):
    """Algorithm X, using integers as bit sets of rows and columns."""
    colrows = [0] * ncols
    for r, cols in enumerate(rows):
        while cols:
            bit = cols & -cols
            colrows[bit.bit_length()-1] |= 1 << r
            cols ^= bit

    conflicts = []
    for cols in rows:
        incompatible = 0
        while cols:
            bit = cols & -cols
            incompatible |= colrows[bit.bit_length()-1]
            cols ^= bit
        conflicts.append(incompatible)

    def visit(cols, options):
        if not cols:
            return True
        best = None
        pending = cols
        while pending:
            bit = pending & -pending
            choices = colrows[bit.bit_length()-1] & options
            if not choices:
                return False
            count = choices.bit_count()
            if best is None or count < best:
                best, candidates = count, choices
            pending ^= bit
        while candidates:
            bit = candidates & -candidates
            r = bit.bit_length()-1
            if visit(cols ^ rows[r], options & ~conflicts[r]):
                return True
            candidates ^= bit
        return False

    return visit((1 << ncols)-1, (1 << len(rows))-1)


def profiles(order):
    """Rows come first for the two point-orbits supporting a fixed block."""
    fixed = sorted(set(permutations((1,)*6 + (0,)*2)))
    ordinary = sorted(set(permutations((2,)*2 + (1,)*3 + (0,)*3)))

    def extend(rows):
        i = len(rows)
        previous_cols = list(zip(*rows))
        if i == 6:
            if all(sum(col) == 5 for col in previous_cols):
                yield previous_cols
            return
        for row in fixed if i < 2 else ordinary:
            if any(previous_cols[c] == previous_cols[c+1] and row[c] > row[c+1]
                   for c in range(7)):
                continue
            if any(sum(x*y for x, y in zip(earlier, row)) !=
                   (4 if order[h]//2 == order[i]//2 else 5)
                   for h, earlier in enumerate(rows)):
                continue
            yield from extend(rows + [row])

    yield from extend([fixed[0]])


def check_five():
    rows, numbers = orbit_rows(5)
    for second in [1, 2]:
        order = [0, second] + [j for j in range(6) if j not in (0, second)]
        count = 0
        for profile in profiles(order):
            count += 1
            # Add eight private columns, one for each required base block.
            masks = []
            for block, edges in rows:
                sizes = Counter(x//5 for x in block)
                signature = tuple(sizes[j] for j in order)
                masks.extend(edges | (1 << (84+i)) for i, col in enumerate(profile)
                             if col == signature)
            # The two fixed blocks cover four pair-orbits. Force them by using
            # one private column in a single row representing both.
            fixed = sum(1 << numbers[(5*j, 5*j+d)] for j in (0, second) for d in (1, 2))
            masks.append(fixed | (1 << 92))
            assert not exact_cover(masks, 93)
        print(f'Order 5, second fixed orbit {second}: {count} profiles, no lift')
        assert count == (0 if second == 1 else 2)


def check_seven():
    rows, numbers = orbit_rows(7)
    # At the fixed point 28 its seven blocks form one orbit, meeting each
    # moving point-orbit once. Normalize independent phases in the two group-orbits.
    masks = [edges for block, edges in rows
             if 28 not in block or (0 in block and 14 in block)]
    assert len(numbers) == 60 and len(masks) == 5776
    assert not exact_cover(masks, 60)
    print('Order 7: 5776 rows, 60 columns, no cover')


if __name__ == '__main__':
    check_five()
    check_seven()
