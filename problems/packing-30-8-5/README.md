# Symmetries of a hypothetical 42-word (30,8,5) code

A 42-word constant-weight code with these parameters is a 5-GDD of type $2^{15}$. Its thirty points have replication seven. Each point has a unique mate, the one point with which it shares no block. All automorphisms preserve the fifteen groups of two mates.

**Theorem.** Every 5-GDD of type $2^{15}$ has trivial automorphism group. Equivalently, a coordinate permutation preserving a 42-word weight-five distance-eight code on thirty coordinates must be the identity.

The existence of an asymmetric design remains open. Brouwer's table gives $41\le A(30,8,5)\le42$. Forbes's Theorem 1.2 lists $2^{15}$ among the possible exceptions. Searches for the exact parameters, constant-weight-code improvements, and subsequent 5-GDD constructions located no decision of this case. [Bounds table](https://aeb.win.tue.nl/codes/Andw.html#d8) · [Forbes](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf)

## Involutions

For an involution $s$, let $g$ count groups fixed pointwise, $h$ groups flipped internally and $j$ interchanged pairs of groups. Then $g+h+2j=15$. A block with at least two fixed points is invariant, since a covered pair determines a unique block. An invariant block through a moved point $x$ contains $sx$, so at most one block through $x$ is invariant. Such a block has at most three fixed points. All $2g$ fixed points meet $x$ unless its mate is fixed, which would force $x$ fixed as well. The seven blocks through $x$ therefore give $2g\le9$.

If $g=0$, no odd-sized block is invariant. Every moved point must be paired with its mate under $s$, since a covered pair $\{x,sx\}$ would force an invariant block. Choose one point from each group. There are $15^2-15=210$ covered pairs crossing from this transversal to its complement. A block meeting the transversal $t$ times and its partner contribute $2t(5-t)$ crossing pairs, a multiple of four. This excludes $g=0$.

For $1\le g\le4$ a block has at most one point from each fixed group. An invariant block thus has either three fixed points and one moved transposition, or one fixed point and two moved transpositions. Let the respective block counts be $u,v$. The $2g(g-1)$ covered pairs of fixed points give $3u=2g(g-1)$, excluding $g=2$. The moved transpositions whose endpoints are covered lie over exchanged groups, two per pair of groups. Each occurs in one invariant block, so $u+2v=2j$.

- If $g=3$, then $u=4$. Each fixed point belongs to two of those four blocks, since it is paired with four other fixed points. Its number of invariant incident blocks is odd by replication seven. Each of the six fixed points therefore needs a block counted by $v$. But $v=j-2\le4$.
- If $g=4$, then $u=8$, $v=j-4$ and $4\le j\le5$. The invariant block count $u+v$ is even because there are 42 blocks, so $j=4$ and $h=3$. A point in an internally flipped group cannot belong to an invariant block because its mate would be present. Its seven blocks can therefore meet at most seven of the eight fixed points.

Thus $g=1$. In this case $u=0$, $v=j$ is positive and even, so $j\in\{2,4,6\}$.

## Excluding the remaining involutions

Let $x,y$ be the fixed mate pair of the involution, and call each of its fourteen two-point orbits on the remaining points a zone. An internal zone consists of mates. The $2j$ other zones are externally paired: the two mates of one zone are the points of a partner zone. Each invariant block joins $x$ or $y$ to two external zones and accounts for every pair between them. Each external zone is used in exactly one invariant block. There are $j=2,4,6$ such blocks.

The blocks through $x$ partition the other 28 moving points into seven sets of four. The invariant blocks give two-zone cells; each exchanged pair of blocks gives a four-zone cell. Indeed, its two blocks through $x$ have disjoint moving sets, exchanged by the involution. Each meets all four zones once. The other fixed point $y$ gives another partition of the fourteen zones. If $a$ invariant blocks contain $x$, then $j-a$ contain $y$. Both counts are odd by replication, and we may exchange $x,y$ so $a\le j-a$. The pencil of $x$ thus has $a$ cells of size two and $(7-a)/2$ cells of size four; use $j-a$ in place of $a$ for $y$.

Record the intersections of the $x$-cells and the $y$-cells. Two short (size-two) cells are disjoint. A short and a long cell intersect in at most one zone, since the short block already uses every cross pair between its two zones. Two long cells intersect in at most two zones: fix one of the two blocks for the first cell and sum its intersections with both blocks of the second cell, each of size at most one. This sum equals the number of common zones. Enumerate the nonnegative intersection matrices with the given row and column sums and entry bounds. Permuting cells of equal size in either pencil only relabels the matrix. Sorting rows of each size and selecting the lexicographically first representative under column permutations within each size gives the following counts.

| $j$ | $a$ | Pencil intersection matrices |
| ---: | ---: | ---: |
| 2 | 1 | 8 |
| 4 | 1 | 5 |
| 6 | 1 | 0 |
| 6 | 3 | 1 |

Number the fourteen zones in the cells of each matrix, treating repeated entries as distinct zones. A zone is external exactly when it lies in a short cell on either side. Enumerate every perfect matching on the $2j$ external zones.

There are 28 blocks avoiding both $x$ and $y$. None is invariant, since an invariant odd block must contain a fixed point. None can meet a zone twice, since its translate would share those two points. Their fourteen block-orbits give the columns of a square binary matrix $A$ on the fourteen zones. Its columns and rows have weight five: moving points each occur in seven blocks, one with each of $x,y$. For $G=AA^{\mathsf T}$, $G_{uu}=5$. If $u,v$ are distinct zones, define $c_x(u,v)$ as two if they share a short $x$-cell, one if they share a long $x$-cell, and zero otherwise. Then
$$
G_{uv}=2-[u,v\text{ externally paired}]-c_x(u,v)-c_y(u,v).
$$
There are initially four covered pairs between two zones, or two if they are matched. Two blocks interchanged in a long pencil cell cover two such pairs, and an invariant block covers four. Each residual block-orbit using both zones covers two. Dividing by two gives the displayed formula.

After discarding negative Gram entries, 6,356 labeled matching cases remain. An integer square matrix gives $\det G=(\det A)^2$. Exact determinant computation leaves 919 singular matrices and five with positive square determinant. For these matrices enumerate the $\binom{14}{5}$ candidate binary columns $v$. A candidate cannot meet a long cell in more than two zones: its intersections with the two blocks of the cell each have size at most one. Every pair on its support must have $G_{uv}>0$. There are two further exact tests.

- If $G$ is singular, $Gz=0$ implies $A^{\mathsf T}z=0$ because $z^{\mathsf T}Gz=\|A^{\mathsf T}z\|^2$. Every column must therefore be orthogonal to an entire rational nullspace basis.
- If $G$ is nonsingular, $A^{\mathsf T}G^{-1}A=I$. Every column must satisfy $v^{\mathsf T}\operatorname{adj}(G)v=\det G$.

All columns are distinct: the scalar product of distinct residual columns sums the intersections of one representative with both translates of the other and is at most two. Therefore there must be at least fourteen candidate supports, and each pair $u,v$ must occur in at least $G_{uv}$ supports. In every case at least one of these conditions fails. The computation uses integer determinants and rational linear algebra throughout.

## Prime-order fixed points

An order-three automorphism fixes both points of every fixed group. Its number $f$ of fixed groups is divisible by three. A block on two fixed points is invariant. If such a block also contains a moved point, it consists of a three-orbit and two fixed points. A given moved point belongs to at most one such block, since that block contains its entire orbit. The seven blocks through this point meet at most eight fixed points, so $f\le4$. If $f=3$, the twelve covered pairs among the six fixed points require twelve invariant blocks. Every such block uses a distinct moved three-orbit. There are only eight. Thus $f=0$. Every nonidentity 3-group stabilizer would contain an element of order three, so a 3-group acting on the fifteen groups acts freely and its order divides fifteen.

The kernel of the action on groups embeds in the direct product of fifteen groups of order two. A prime order $p>15$ is therefore impossible. For $p=7,11,13$ any block on two fixed points is pointwise fixed since $p>5$. Hence on $f>1$ fixed groups the fixed blocks induce a 5-GDD. Its replication must be $(2f-2)/4$. For $p=11,13$, $f=4,2$ respectively, and for $p=7$, $f=8$ or $1$. Replication excludes all but $(p,f)=(7,1)$.

In that case label the moving points by four consecutive copies of $\mathbb Z_7$ with simultaneous translation. The first two copies are paired at equal coordinates, as are the last two. The remaining fixed points 28 and 29 are mates. The 420 covered pairs form 60 orbits. The 42 blocks must form six orbits of size seven. A five-subset generates a feasible orbit precisely when its ten pairs are covered and belong to ten distinct pair-orbits. The seven blocks through 28 form one orbit. Each representative through 28 has one point from each moving copy, by coverage at 28. Independent coordinate translations in the two pairs of copies allow the points in copies zero and two to be set to zero. This leaves 5,776 candidate block-orbits. Exhaustive exact cover on the 60 pair-orbits gives no solution.

## Excluding a free order-three action

A free cyclic action on the thirty points has ten point-orbits of size three, paired externally in five pairs. A single three-orbit cannot have an invariant matching internally. Each block-orbit has size three. Represent its base block by the ten multiplicities of its point-orbits. No block can contain all three points of one orbit because it would meet a distinct translate in at least three points. The three pairs within each point-orbit require exactly one entry equal to two across the fourteen columns. Two different point-orbits have six covered pairs if matched and nine otherwise, so their row dot product is two or three respectively. Hence a column cannot contain two entries equal to two. There are ten double columns and four pure columns of five ones.

The scalar product of distinct columns is at most three. Indeed, it sums the intersections of one representative block with all three translates of the other. Each intersection has size at most one. To enumerate the four pure columns, specify for each of the ten zones a four-bit membership mask. Sort the ten masks to allow relabeling of the zones. Retain the cases with pure column sums five and pairwise dot products at most three. This gives 1,827 shapes before permuting the four pure columns and 124 afterward. Enumerate each of the 945 perfect matchings on the ten zones for each shape, so relabeling the zones before selecting their mates loses no cases.

Each zone owns its unique double column. Choose its other three zones from the remaining nine. Subtract one from the appropriate pair budgets for pure occurrences and singleton-singleton pairs, and two for double-singleton pairs. Skip choices with a negative budget or a column dot product exceeding three. Choose next the unfilled double column with the fewest remaining possibilities and exhaust all its choices. Across 117,180 matching cases, 23,611,957 recursive calls give no full occupancy matrix. Thus a free order-three action is also impossible.

## Order five

An order-five action fixes $f=0,5$, or $10$ groups. A block determined by two fixed points must be pointwise fixed. The case $f=10$ would require nonintegral replication on the fixed points. In the case $f=5$, the fixed subdesign would have ten points, each of replication two, and four blocks. The ten points would require ten distinct intersecting block pairs, while four blocks give only six pairs.

For $f=0$ there are six moving point-orbits numbered $0,\ldots,5$. Pair consecutive orbits, matching points at equal coordinates. A fixed block must be a whole point-orbit. The number of fixed blocks is two modulo five and at most six, hence exactly two. Up to relabeling they are orbits 0 and 1 or orbits 0 and 2. Eight further block-orbits of size five are required.

Record the six orbit occupancies of one representative of each of these eight block-orbits as columns of a matrix. Each column sums to five. For a point-orbit supporting a fixed block, the row consists of six ones and two zeros. Each point has six further incidences and all internal pairs are already used. For any other row its entries $m_i$ satisfy $\sum_i m_i=7$ by replication and $\sum_i\binom{m_i}{2}=2$ by the ten internal pairs. Hence its entries are two twos, three ones and three zeros. For two different rows the dot product equals four if the orbits contain mates, and five otherwise, by counting the twenty or twenty-five covered pairs between the orbits.

Place the fixed rows first, in either of the two specified group configurations. Sort the columns lexicographically. When a new row is added, ties among all preceding entries must be broken in nondecreasing order. Enumerating every allowed row with these conditions and checking the column sums gives zero matrices for fixed orbits 0 and 1, and two matrices for fixed orbits 0 and 2. For each surviving matrix, enumerate block-orbits with the required column signatures. An exact cover must include one candidate for each column and cover each of the 84 pair-orbits once, including the four already covered by the two fixed blocks. Neither matrix admits a cover.

## Conclusion and reproduction

Every nontrivial finite automorphism group has an element of prime order. The exclusions above exhaust those primes, proving the theorem. Removing any mate pair also gives a configuration on 28 points. [Residual configuration](residual.md)

Run these commands from the repository root with Python 3.10 or later and a C++20 compiler.

```sh
python problems/packing-30-8-5/check_involution.py
c++ -std=c++20 -O3 problems/packing-30-8-5/check_order_three.cpp -o /tmp/check_order_three
/tmp/check_order_three
python problems/packing-30-8-5/check_automorphisms.py
```

The three checkers cover orders two, three, and five/seven, respectively. [Involution checker](check_involution.py) · [Order-three checker](check_order_three.cpp) · [Order-five and order-seven checker](check_automorphisms.py)
