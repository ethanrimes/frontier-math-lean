# Symmetry of a 32-block packing on 27 points

A packing of this size can have only a power of two as its coordinate automorphism group order. The order-five case uses a finite enumeration of developed blocks. [Exclusion of all odd prime orders](odd-order.md) · [Enumeration](check_order_five.py)

Any 32-block packing must also differ from the published 31-block seed in at least ten of the seed’s blocks, even after relabeling. An exhaustive search verified this intersection bound. [Seed comparison](seed-trades.md)

## Order three

A family of 32 five-element subsets of a 27-point set in which no pair is repeated cannot admit a permutation of order three preserving the family. This excludes one construction strategy for attaining the upper bound 32 in the published range 31–32 for A(27,8,5). The existence of a family of size 32 without this symmetry is still open in the sources checked. [Brouwer’s constant-weight code table](https://aeb.win.tue.nl/codes/Andw.html#d8)

Let an order-three permutation act on such a family. Write f for its number of fixed points. Point and block orbits each have length one or three. Each point belongs to at most six blocks because each incident block uses four distinct other points. The deficits from six sum to 6 · 27 − 5 · 32 = 2. A moving point belongs to a triple of points of the same replication, so all moving points have replication six, and some fixed point has positive deficit. In particular f is positive and divisible by three.

A fixed block consists of either five fixed points or a single moving triple and two fixed points. Denote their counts by a and b, respectively. Each moving triple occurs in at most one fixed block, because a repeated triple repeats a pair. Likewise, each pair of fixed points occurs in at most one mixed fixed block. A moving block contains at most one fixed point, because two fixed points would occur together in all three blocks in its orbit. We have a+b ≡ 32 mod 3.

Consider a moving point. Its six blocks cover 24 of the other 26 points. At most one of the six is a fixed block and contains two fixed points. Each other block contains at most one. Thus it meets at most seven fixed points and misses at most two, giving f ≤ 9. The three possibilities are f = 3, 6, 9.

- **Nine fixed points.** The fixed points have 6 · 9 − 2 = 52 incidences with blocks. Each all-fixed block uses ten pairs of fixed points, so a ≤ 3. At most six moving triples are available, so b ≤ 6. Yet the fixed incidences number at most 5a+2b+(32−a−b) = 32+4a+b ≤ 50.
- **Six fixed points.** At least four have replication six. For one such point let x and y count its incident all-fixed and mixed fixed blocks. Then 4x+y ≤ 5 counts its fixed neighbors, and x+y is divisible by three since the other incident blocks occur in triples. Its moving neighbors number 3y+4(6−x−y) ≤ 21. These inequalities force x = 0 and y = 3. Thus an all-fixed block could use only the at most two deficient fixed points, and a = 0. Since b ≤ 7 and b ≡ 32 mod 3, we have b ≤ 5. But the four or more replication-six fixed points already require at least twelve incidences with mixed fixed blocks, more than 2b.
- **Three fixed points.** Here a = 0 and b ≤ 3 because the two fixed points of a mixed block form an edge in a simple graph on the three points. The congruence forces b = 2. The two edges give fixed-point degrees 2, 1, 1. The respective replications are congruent to those degrees modulo three and are at most six, so their sum is at most 5+4+4 = 13. The required sum is 6 · 3 − 2 = 16.

The Lean certificate assumes the orbit-count inequalities established above and proves their incompatibility. Run `lake build FrontierMath.Packing27OrderThree` from the repository root. The fixed-point pair graph on the nonisolated vertices gives the hypothesis `nonisolated`. The passage from an arbitrary permutation and packing to these hypotheses is given here in prose. [Packing27OrderThree.lean](../../FrontierMath/Packing27OrderThree.lean)

## Checking the result

From the repository root, run `lake build FrontierMath.Packing27OrderThree`. [Lean source](Proof.lean)
