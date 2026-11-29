# Symmetries of a hypothetical 42-word (30,8,5) code

A 42-word constant-weight code with these parameters is a 5-GDD of type $2^{15}$. Its thirty points have replication seven. Each point has a unique mate, the one point with which it shares no block. All automorphisms preserve the fifteen groups of two mates.

**Restriction.** Every automorphism has order $1,2,3$, or $4$. Every involution fixes exactly two points, which form one group. Every element of order three acts freely on points and groups. The Sylow 3-subgroup has order at most three.

This leaves the existence question open, including for an asymmetric design. Brouwer's table gives $41\le A(30,8,5)\le42$. Forbes's Theorem 1.2 lists $2^{15}$ among the possible exceptions. Searches for the exact parameters, constant-weight-code improvements, and subsequent 5-GDD constructions located no decision of this case. [Bounds table](https://aeb.win.tue.nl/codes/Andw.html#d8) · [Forbes](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf)

## Involutions

For an involution $s$, let $g$ count groups fixed pointwise, $h$ groups flipped internally and $j$ interchanged pairs of groups. Then $g+h+2j=15$. A block with at least two fixed points is invariant, since a covered pair determines a unique block. An invariant block through a moved point $x$ contains $sx$, so at most one block through $x$ is invariant. Such a block has at most three fixed points. All $2g$ fixed points meet $x$ unless its mate is fixed, which would force $x$ fixed as well. The seven blocks through $x$ therefore give $2g\le9$.

If $g=0$, no odd-sized block is invariant. Every moved point must be paired with its mate under $s$, since a covered pair $\{x,sx\}$ would force an invariant block. Choose one point from each group. There are $15^2-15=210$ covered pairs crossing from this transversal to its complement. A block meeting the transversal $t$ times and its partner contribute $2t(5-t)$ crossing pairs, a multiple of four. This excludes $g=0$.

For $1\le g\le4$ a block has at most one point from each fixed group. An invariant block thus has either three fixed points and one moved transposition, or one fixed point and two moved transpositions. Let the respective block counts be $u,v$. The $2g(g-1)$ covered pairs of fixed points give $3u=2g(g-1)$, excluding $g=2$. The moved transpositions whose endpoints are covered lie over exchanged groups, two per pair of groups. Each occurs in one invariant block, so $u+2v=2j$.

- If $g=3$, then $u=4$. Each fixed point belongs to two of those four blocks, since it is paired with four other fixed points. Its number of invariant incident blocks is odd by replication seven. Each of the six fixed points therefore needs a block counted by $v$. But $v=j-2\le4$.
- If $g=4$, then $u=8$, $v=j-4$ and $4\le j\le5$. The invariant block count $u+v$ is even because there are 42 blocks, so $j=4$ and $h=3$. A point in an internally flipped group cannot belong to an invariant block because its mate would be present. Its seven blocks can therefore meet at most seven of the eight fixed points.

Thus $g=1$. In this case $u=0$, $v=j$ is positive and even, so $j\in\{2,4,6\}$.

## Orders three and seven or larger

An order-three automorphism fixes both points of every fixed group. Its number $f$ of fixed groups is divisible by three. A block on two fixed points is invariant. If such a block also contains a moved point, it consists of a three-orbit and two fixed points. A given moved point belongs to at most one such block, since that block contains its entire orbit. The seven blocks through this point meet at most eight fixed points, so $f\le4$. If $f=3$, the twelve covered pairs among the six fixed points require twelve invariant blocks. Every such block uses a distinct moved three-orbit. There are only eight. Thus $f=0$. Every nonidentity 3-group stabilizer would contain an element of order three, so a 3-group acting on the fifteen groups acts freely and its order divides fifteen.

An element of order six would commute with its cube and preserve the unique group fixed pointwise by that involution. Its square has order three and cannot preserve any group. For an element of order eight all points moved by its fourth power would have to occur in eight-cycles. There are exactly 28 such points. This excludes order eight.

The kernel of the action on groups embeds in the direct product of fifteen groups of order two. A prime order $p>15$ is therefore impossible. For $p=7,11,13$ any block on two fixed points is pointwise fixed since $p>5$. Hence on $f>1$ fixed groups the fixed blocks induce a 5-GDD. Its replication must be $(2f-2)/4$. For $p=11,13$, $f=4,2$ respectively, and for $p=7$, $f=8$ or $1$. Replication excludes all but $(p,f)=(7,1)$.

In that case label the moving points by four consecutive copies of $\mathbb Z_7$ with simultaneous translation. The first two copies are paired at equal coordinates, as are the last two. The remaining fixed points 28 and 29 are mates. The 420 covered pairs form 60 orbits. The 42 blocks must form six orbits of size seven. A five-subset generates a feasible orbit precisely when its ten pairs are covered and belong to ten distinct pair-orbits. The seven blocks through 28 form one orbit. Each representative through 28 has one point from each moving copy, by coverage at 28. Independent coordinate translations in the two pairs of copies allow the points in copies zero and two to be set to zero. This leaves 5,776 candidate block-orbits. Exhaustive exact cover on the 60 pair-orbits gives no solution.

## Order five

An order-five action fixes $f=0,5$, or $10$ groups. A block determined by two fixed points must be pointwise fixed. The case $f=10$ would require nonintegral replication on the fixed points. In the case $f=5$, the fixed subdesign would have ten points, each of replication two, and four blocks. The ten points would require ten distinct intersecting block pairs, while four blocks give only six pairs.

For $f=0$ there are six moving point-orbits numbered $0,\ldots,5$. Pair consecutive orbits, matching points at equal coordinates. A fixed block must be a whole point-orbit. The number of fixed blocks is two modulo five and at most six, hence exactly two. Up to relabeling they are orbits 0 and 1 or orbits 0 and 2. Eight further block-orbits of size five are required.

Record the six orbit occupancies of one representative of each of these eight block-orbits as columns of a matrix. Each column sums to five. For a point-orbit supporting a fixed block, the row consists of six ones and two zeros. Each point has six further incidences and all internal pairs are already used. For any other row its entries $m_i$ satisfy $\sum_i m_i=7$ by replication and $\sum_i\binom{m_i}{2}=2$ by the ten internal pairs. Hence its entries are two twos, three ones and three zeros. For two different rows the dot product equals four if the orbits contain mates, and five otherwise, by counting the twenty or twenty-five covered pairs between the orbits.

Place the fixed rows first, in either of the two specified group configurations. Sort the columns lexicographically. When a new row is added, ties among all preceding entries must be broken in nondecreasing order. Enumerating every allowed row with these conditions and checking the column sums gives zero matrices for fixed orbits 0 and 1, and two matrices for fixed orbits 0 and 2. For each surviving matrix, enumerate block-orbits with the required column signatures. An exact cover must include one candidate for each column and cover each of the 84 pair-orbits once, including the four already covered by the two fixed blocks. Neither matrix admits a cover.

## Reproduction

Run `python problems/packing-30-8-5/check_automorphisms.py` from the repository root, with Python 3.10 or newer. The script enumerates all five-subsets, selects one representative per orbit, checks pair coverage, constructs both order-five matrices, and exhausts both exact-cover problems using Algorithm X. Its only symmetry reductions are those described above. [Verification script](check_automorphisms.py)
