# Odd-order automorphisms of a 32-block packing on 27 points

**Theorem.** If a binary constant-weight code with parameters $(27,8,5)$ has 32 words, its coordinate-permutation automorphism group is a 2-group. The group may be trivial. This restriction leaves the published range $31\le A(27,8,5)\le32$ unchanged. [Brouwer’s table](https://aeb.win.tue.nl/codes/Andw.html#d8)

Regard each word as a five-point block. Two blocks intersect in at most one point. Each point lies in at most six blocks, since every block on the point uses four other points. The sum of the deficits from replication six is $6\cdot27-5\cdot32=2$. Hence every point has replication at least four, and every point moved by an automorphism of odd prime order $p$ has replication six, since its entire orbit has the same deficit. In particular, every moved point meets 24 of the other 26 points in its blocks.

The order-three case is proved separately. The two cases below exclude every remaining odd prime order. Cauchy’s theorem then implies the stated restriction on the finite automorphism group. [Order-three argument and Lean certificate](README.md)

## Primes at least seven

Suppose an automorphism has prime order $p\ge7$. There is a fixed point since the total deficit is two. Each fixed point has fewer than $p$ incident blocks, so every one of those blocks is fixed. A fixed block is pointwise fixed, since it has just five points. Thus no moved point meets any fixed point in a block. The existence of a moved point limits the number of fixed points to two. This contradicts the existence of a five-point block through any fixed point.

## Order five

Write $f$ for the number of fixed points. A fixed block either consists of fixed points or is a whole moving point orbit. A moving block contains at most one fixed point: any two fixed points in it would occur together in all its translates. A moved point therefore meets at most six fixed points and misses at most two, giving $f\le8$. Since $f\equiv27\pmod5$, we have $f=2$ or $7$.

For $f=7$, at most one all-fixed block exists, as two five-subsets of seven points intersect in at least three points. Every fixed point has replication at least four and lies in at most one fixed block, so it lies in at least five moving blocks. This requires at least 35 incidences between fixed points and moving blocks. Each of the 32 blocks accounts for at most one such incidence.

For $f=2$, both fixed points lie in exactly five blocks. Each supplies one orbit of five blocks, and those two orbits are distinct. All fixed blocks are whole moving point orbits. Their number is congruent to 32 modulo five and is at most five, hence exactly two. There are four remaining orbits of five moving blocks, with no fixed points in those blocks. It remains to test this orbit structure.

### Finite enumeration

Label the five moving point orbits $G_0,\ldots,G_4$, with $G_0,G_1$ the fixed whole-orbit blocks. Inside each orbit identify the five points with $\mathbb Z/5\mathbb Z$ so the automorphism adds one. Each orbit of blocks through a fixed point uses one moving point from each of four **different** groups in its base block. Otherwise a pair consisting of the fixed point and a moving point occurs in more than one translate. Record the omitted groups by $m_1,m_2$, one for each labelled fixed point.

For each of the four ordinary block orbits, record its occupancy vector $c$ whose component $c_i$ counts its base block's points in $G_i$. The following necessary tests restrict these vectors.

- Their component sums are five. For $i=0,1$ we have $c_i\le1$ because the fixed block $G_i$ already uses its ten internal pairs. For every group, $c_i\le2$: a base block with three points there would use at least $5\binom32=15$ internal pair incidences in its five translates. For each group, at most two of the four ordinary base blocks can use two points there.
- Across ordinary base blocks, the occupancy of group $i$ sums to $6-\mathbf1_{i<2}-\#\{h:m_h\ne i\}$. An orbit of five blocks with $c_i$ base points in $G_i$ contributes $c_i$ to the replication of *each* point of $G_i$.
- For $i<j$ there are 25 intergroup pairs. Each ordinary orbit uses $5c_ic_j$ and each of the fixed-point block orbits uses five when it omits neither group. Thus the sum of $c_ic_j$ over the ordinary orbits, plus the number of fixed-point orbits omitting neither group, is at most five.

There are 22 possible individual occupancy vectors. The program iterates all four-element multisets of these vectors, including multisets with repetitions. Applying the tests and retaining both orders of distinct omissions leaves 28 labelled occupancy patterns.

Within the first fixed-point base block, choose the origins of the four represented groups so all its moving coordinates are zero. These are independent relabellings commuting with addition by one. For every other base block, a group containing exactly one point serves as an anchor: replace the base by the unique one of its five translates with that coordinate zero. Such a group exists for every ordinary vector since its sum is odd and each entry is at most two. All other coordinates are enumerated, including all ten two-subsets when the occupancy is two. The search uses neither a multiplicative normalization of the coordinates nor an interchange of the fixed points.

For each candidate base, the program forms all five translates and computes the mask of their actual unordered point pairs on the 27 labelled vertices. It discards a base if a pair repeats within these translates. A disjoint-mask test enforces compatibility with both fixed whole-orbit blocks, both fixed-point block orbits, and each previously chosen ordinary orbit. Backtracking exhausts one candidate for each of the four ordinary orbits. The 28 labelled patterns generate 1,680 compatible fixed-point phase cases. None has a complete lift.

Run the following command from the repository root. It uses only the Python standard library.

```sh
python problems/packing-27-8-5/check_order_five.py
```

The finite order-five exclusion is computational. The earlier order-three arithmetic certificate has a separate Lean build. The published 31-word code is due to Aw, Chee and Ling, *Six New Constant Weight Binary Codes*, Ars Combinatoria 67 (2003), 313–318. Searches by the packing-design and constant-weight-code names located this lower bound and results for particular prescribed cyclic groups. They did not locate a general exclusion of all odd-order automorphisms for size 32. [Published 31-word construction](https://aeb.win.tue.nl/codes/cwc/d8/a27.8.5.31) · [Checker](check_order_five.py)
