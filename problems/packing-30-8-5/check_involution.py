"""Exclude an involution on a 5-GDD of type 2^15, using exact integer arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt, lcm

POINTS = range(14)
PAIRS = list(combinations(POINTS, 2))
BLOCKS = list(combinations(POINTS, 5))


def pencil_shapes(short_count, left_short):
    right_short = short_count-left_short
    left = [2]*left_short + [4]*((7-left_short)//2)
    right = [2]*right_short + [4]*((7-right_short)//2)
    perms = [p + q for p in permutations(range(right_short))
             for q in permutations(range(right_short, len(right)))]

    def extend(rows, remaining):
        i = len(rows)
        if i == len(left):
            if any(remaining):
                return
            # Row and column permutations respect the two cell sizes.
            for p in perms:
                image = [tuple(row[k] for k in p) for row in rows]
                if sorted(image[:left_short]) + sorted(image[left_short:]) < rows:
                    return
            yield rows
            return
        bounds = []
        for k, space in enumerate(remaining):
            small = (i < left_short) + (k < right_short)
            bounds.append(min(space, 2-small))
        for row in product(*(range(b+1) for b in bounds)):
            if sum(row) != left[i]:
                continue
            if i and i != left_short and rows[-1] > row:
                continue
            if any(k+1 != right_short and row[k] > row[k+1] and
                   all(earlier[k] == earlier[k+1] for earlier in rows)
                   for k in range(len(right)-1)):
                continue
            yield from extend(rows+[row], [space-n for space, n in zip(remaining, row)])

    yield from extend([], right)


def matchings(items):
    if not items:
        yield []
        return
    first, *rest = items
    for i, other in enumerate(rest):
        for remaining in matchings(rest[:i]+rest[i+1:]):
            yield [(first, other)] + remaining


def determinant(matrix):
    """Fraction-free Gaussian elimination with exact divisions (Bareiss)."""
    work = [row.copy() for row in matrix]
    size = len(work)
    sign, previous = 1, 1
    for i in range(size-1):
        k = next((k for k in range(i, size) if work[k][i]), None)
        if k is None:
            return 0
        if k != i:
            work[i], work[k] = work[k], work[i]
            sign = -sign
        pivot = work[i][i]
        for k in range(i+1, size):
            entry = work[k][i]
            for j in range(i+1, size):
                work[k][j] = (pivot*work[k][j] - entry*work[i][j]) // previous
        previous = pivot
    return sign*work[-1][-1]


def null_vectors(matrix):
    """Construct a rational nullspace basis, then clear all denominators."""
    n = len(matrix)
    rows = [[Fraction(x) for x in row] for row in matrix]
    pivots = []
    for j in range(n):
        rank = len(pivots)
        k = next((k for k in range(rank, n) if rows[k][j]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        pivot_row = [v/rows[rank][j] for v in rows[rank]]
        rows[rank] = pivot_row
        for k in range(n):
            if k != rank and rows[k][j]:
                coefficient = rows[k][j]
                rows[k] = [v - coefficient*w for v, w in zip(rows[k], pivot_row)]
        pivots.append(j)
    for free in (i for i in range(n) if i not in pivots):
        vector = [Fraction(0)]*n
        vector[free] = Fraction(1)
        for i, p in enumerate(pivots):
            vector[p] = -rows[i][free]
        scale = lcm(*(x.denominator for x in vector))
        yield [int(scale*x) for x in vector]


def adjugate(matrix):
    # The Gram matrix is symmetric, so its cofactor matrix is its adjugate.
    n = len(matrix)
    return [[(-1)**(i+j)*determinant([r[:j]+r[j+1:] for k, r in enumerate(matrix) if k != i])
             for j in range(n)] for i in range(n)]


def impossible_gram(gram, det, columns):
    if det:
        adj = adjugate(gram)
        # Every column v of an invertible A obeys v^T (A A^T)^(-1) v = 1.
        columns = [col for col in columns if sum(adj[i][k] for i in col for k in col) == det]
    else:
        for vector in null_vectors(gram):
            columns = [col for col in columns if sum(vector[i] for i in col) == 0]
    # A pure orbit representative cannot coincide in three zones with another,
    # so all columns are distinct.
    if len(columns) < 14:
        return True
    counts = Counter(pair for col in columns for pair in combinations(col, 2))
    return any(counts[i, k] < gram[i][k] for i, k in PAIRS)


def check():
    totals = Counter()
    for short_count in (2, 4, 6):
        for left_short in range(1, short_count//2+1, 2):
            right_short = short_count-left_short
            for shape in pencil_shapes(short_count, left_short):
                totals['pencil shapes'] += 1
                zones = [(i, k) for i, row in enumerate(shape)
                         for k, multiplicity in enumerate(row) for _ in range(multiplicity)]
                external = [x for x, (i,k) in enumerate(zones) if i < left_short or k < right_short]
                base = [[5 if i == j else 0 for j in POINTS] for i in POINTS]
                for x, y in PAIRS:
                    i, k = zones[x]
                    p, q = zones[y]
                    base[x][y] = base[y][x] = (2 - (1 + (i < left_short))*(i == p)
                                                  - (1 + (k < right_short))*(k == q))
                cells = [{i for i in POINTS if coord[i] == label}
                         for coord in zip(*zones) for label in set(coord)]
                allowed = [col for col in BLOCKS if all(len(set(col) & cell) <= 2 for cell in cells)]
                for matching in matchings(external):
                    if any(base[x][y] < 1 for x, y in matching):
                        continue
                    totals['matching cases'] += 1
                    gram = [r.copy() for r in base]
                    for x, y in matching:
                        gram[x][y] -= 1
                        gram[y][x] -= 1
                    det = determinant(gram)
                    if det < 0 or isqrt(det)**2 != det:
                        continue
                    totals['positive square' if det else 'singular'] += 1
                    columns = [col for col in allowed if all(gram[x][y] > 0 for x,y in combinations(col,2))]
                    if not impossible_gram(gram, det, columns):
                        raise AssertionError((zones, matching, det))
    print(dict(totals))
    assert totals == {'pencil shapes': 14, 'matching cases': 6356, 'positive square': 5, 'singular': 919}


if __name__ == '__main__':
    check()
