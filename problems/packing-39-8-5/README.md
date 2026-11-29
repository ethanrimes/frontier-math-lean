# A(39,8,5) is 70

**The largest binary code of length 39, constant weight five, and minimum Hamming distance eight has 70 words.** The new construction gives 70 five-point blocks on points 0 through 38. Each unordered pair appears in at most one block. [Block list](packing-70.txt) · [Lean theorem](Proof.lean)

The Hamming distance of two weight-five words with supports $B$ and $C$ is $10-2|B\cap C|$. Each block through a point uses four distinct other points, and these other points are disjoint across the blocks through it. The replication at each point is at most $\lfloor38/4\rfloor=9$, so a packing has at most $\lfloor39\cdot9/5\rfloor=70$ blocks. In a 70-block packing the total replication is 350, which is one less than $39\cdot9$. Therefore, a single point $s$ has replication eight and the rest have replication nine. The graph of uncovered pairs, called the leave, has degree six at $s$ and degree two elsewhere.

## The construction

The automorphism fixes points 0 through 8, with $s=8$. It rotates the ten triples
$$
O_j=\{9+3j,10+3j,11+3j\},\qquad 0\le j\le9.
$$
The first two blocks are $\{8,0,2,4,6\}$ and $\{8,1,3,5,7\}$. The next eight are $O_j\cup\{j,j+1\bmod 8\}$ for $0\le j\le7$. The remaining sixty blocks are three rotations of each of the twenty representatives. The first ten rows of the block list are the fixed blocks. Starting at row eleven, every third row is an orbit representative, followed by its two nontrivial rotations. [Machine-readable block list](packing-70.txt)

The search first chose which moving triples meet each representative. Each ordinary fixed point lies in two representatives. Its eight available triples exclude the two used with that point in the fixed blocks. The special point also lies in two representatives and leaves both triples $O_0$ and $O_3$ uncovered. Its eight available triples are partitioned into two four-sets. Each of the two representatives without a fixed point meets both $O_0$ and $O_3$. The other six triples among $O_0,\ldots,O_7$ are partitioned into two three-sets, one for each representative.

An integer feasibility search selected these partitions with at most three occurrences of each pair of distinct moving triples. Each occurrence of a triple in a representative was then assigned a phase in $\mathbb Z/3\mathbb Z$ to specify the point used. The cyclic differences for every pair of triples had to be distinct across the representatives that meet both. When there are three such representatives, their differences sum to zero in $\mathbb Z/3\mathbb Z$, and it suffices to require that the first two differ. Gaussian elimination and exact branching solved the resulting equations and inequalities. The certificate checks all 700 pairs directly.

## Prime orders at least five

Suppose that an automorphism has prime order $p\ge5$. Write $f$ for the number of fixed points, $L$ for the number of fixed leave neighbors of $s$, and $u$ for the number of blocks through $s$ that are fixed as sets. Point and block orbits have size either one or $p$. Every ordinary fixed point has both leave neighbors fixed because its leave degree is two. A block containing a fixed point that is fixed as a set must be pointwise fixed, because its remaining slots number only four. Moreover, a block containing a pair of fixed points must be fixed as a set, by uniqueness of the block covering that pair. It follows that
$$
f=1+L+4u,\qquad u\equiv8\pmod p,
$$
and each ordinary fixed point is on exactly $(f-3)/4$ pointwise fixed blocks.

For $p\ge7$, all six leave neighbors of $s$ are fixed, so $f=7+4u$. If $p\ge11$, the congruence and $0\le u\le8$ force $u=8$, hence $f=39$, a contradiction. For $p=7$, a nontrivial action forces $u=1$ and $f=11$. Each of the ten ordinary fixed points lies in two pointwise fixed blocks. The pointwise fixed blocks would therefore have $1+10\cdot2=21$ incidences, which cannot be a multiple of five.

For $p=5$, the leave-neighbor count is $L=1$ or $6$ and the stable-block count at $s$ is $u=3$ or $8$. Consequently $f\in\{14,19,34,39\}$. The ordinary fixed-point count requires $f\equiv3\pmod4$, and $f=39$ would make the action trivial. For $f=19$, we get $u=3$ and exactly $(3+18\cdot4)/5=15$ pointwise fixed blocks. Each fixed point lies on five further blocks, all of which are moved, so there are 95 incidences between moved blocks and fixed points. Every moved block contains at most one fixed point, since any block containing two fixed points is fixed as a set. There are only 70 blocks in the packing.

## Order three

An order-three automorphism has $f$ fixed points and $(39-f)/3$ moved point orbits. Let $A$ count pointwise fixed blocks and $B$ count setwise fixed blocks that contain one moved orbit and two fixed points. The latter blocks use different moved orbits, because each such block uses all internal pairs of its moved orbit. Counting covered pairs among fixed points gives
$$
10A+B=\binom f2-(f-1)-L/2,\qquad B\le(39-f)/3.
$$
A length-three block orbit can contain at most one fixed point. Counting fixed-point incidences in those blocks gives $9f-1-5A-2B\le70-A-B$. Consequently,
$$
9f-71\le4A+B\le\frac{f^2-4f+41}{5}.
$$
This implies $f^2-49f+396\ge0$. For $12\le f\le36$, the same expression equals $(f-12)(f-37)-48<0$. The remaining candidates are the positive multiples of three below 12. If $f=3$, then $L=0$ because $L$ is a multiple of three and $L\le f-1$. Each ordinary fixed point needs both leave neighbors fixed and cannot use $s$, so this case is impossible.

- **Six fixed points.** No ordinary fixed point has enough covered pairs with fixed points to belong to a pointwise fixed block, so $A=0$. The parity of the fixed leave degree sum forces $L$ even, hence $L=0$ and $B=10$. The fixed leave is a cycle on the five ordinary fixed points and an isolated special point. The fixed pairs of the ten mixed blocks therefore form a five-cycle with a hub. The ten mixed blocks use ten of the eleven moved point orbits. Eleven length-three block orbits contain one fixed point, leaving nine length-three block orbits with no fixed point.
- **Nine fixed points.** Any two pointwise fixed blocks have exactly one common point and there cannot be three, so $A\le2$. Here $L=0$ or $6$. The fixed pairs number 28 or 25, and $B\le10$, so $A=2$. Their common point must be $s$, since every ordinary fixed point has only six covered pairs with fixed points. The two pointwise fixed blocks cover all eight fixed pairs through $s$, so $L=0$ and $B=8$. The fixed pairs of the eight mixed blocks form a 2-regular bipartite graph between the two sets of four ordinary fixed points in the pointwise fixed blocks. It is an eight-cycle or two four-cycles. Eighteen length-three block orbits contain one fixed point, leaving two length-three block orbits with no fixed point.

## Binary Hamming-distance theorem

The declaration `FrontierMath.binaryCode39_exact` states that 70 is the greatest cardinality of a finite set of actual binary words of length 39 with weight five and minimum Hamming distance at least eight. Its proof identifies each word with its support and derives the support-intersection criterion from mathlib’s Hamming distance. The explicit block certificate and the upper bound then apply in both directions. An independent bitwise distance check on the witness finds 1,396 word pairs at distance eight and 1,019 at distance ten, accounting for all 2,415 pairs. [Binary theorem](Binary.lean) · [Block certificate](packing-70.txt)

```sh
lake build FrontierMath.Packing39Binary
lake env leanchecker FrontierMath.Packing FrontierMath.Packing39Exact FrontierMath.Packing39Binary
```

## Checking the deductions

Run `python problems/packing-39-8-5/check.py` from the repository root to verify the block list and cyclic development, check the published 69-word seed, and reproduce the necessary orbit counts. Run `lake build FrontierMath.Packing39Exact` to verify the certificate and the upper bound in Lean. The principal declaration is `FrontierMath.packing39_exact`. The prime-order exclusions use the orbit deductions in the text and separate Lean arithmetic. [Exact Lean proof](Proof.lean) · [Lean orbit arithmetic](OddPrimeCounts.lean) · [Published seed supports](../../data/packing-39-69.txt)

## Prior work

As checked on November 29, 2026, Brouwer's table listed 69–70 and credited its 69-word construction to Jordan Boisclair. Searches for the exact code and packing parameters, including searches for automorphism exclusions and cyclic constructions, found no earlier 70-block construction or prime-order exclusion. [Bounds and references](https://aeb.win.tue.nl/codes/Andw.html#d8)
