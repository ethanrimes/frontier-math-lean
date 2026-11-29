# Weight-five constant-weight codes

Represent a binary word by the set of positions of its five ones. The Hamming distance between two words with supports $B_1,B_2$ is $10-2|B_1\cap B_2|$. Thus a distance-eight code is a family of five-point blocks in which every unordered pair belongs to at most one block.

For a fixed point, the blocks containing it each use four other points and these sets of four are disjoint. Its replication is at most $\lfloor(n-1)/4\rfloor$. Counting incidences gives $5\,|\mathcal B|\le n\lfloor(n-1)/4\rfloor$.

| Target | Published range | Seed |
| --- | ---: | --- |
| $A(27,8,5)$ | 31–32 | [Brouwer's listing of Aw, Chee and Ling's code](https://aeb.win.tue.nl/codes/cwc/d8/a27.8.5.31) |
| $A(30,8,5)$ | 41–42 | [Brouwer's listing of the 41-word code](https://aeb.win.tue.nl/codes/cwc/d8/a30.8.5.41) |
| $A(39,8,5)$ | 69–70 | [Brouwer's listing of the 69-word code](https://aeb.win.tue.nl/codes/cwc/d8/a39.8.5.69H) |

The [bounds table](https://aeb.win.tue.nl/codes/Andw.html#d8) gives the provenance and references. The seed files convert those words to zero-based supports in left-to-right order.

## Neighborhood search

Each trial removes a random set of blocks, lists all five-cliques of the uncovered-pair graph, and seeks a disjoint-pair packing of one more block than was removed. If this fails, a same-size repair can move the search to a different seed. The repair search has a per-call limit of 5,000 nodes. The search uses empirically chosen neighborhood sizes.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic tools/packing_search.cpp -o /tmp/packing_search
/tmp/packing_search 27 data/packing-27-31.txt 120000 4 15 677
/tmp/packing_search 30 data/packing-30-41.txt 90000 5 17 699
/tmp/packing_search 39 data/packing-39-69.txt 120000 7 20 128
```

The 27-point run completed 120,000 trials with 89,596 successful same-size repairs. The 30-point run completed 90,000 trials with 80,555 successful same-size repairs. The 39-point run completed 120,000 trials with 112,400 successful same-size repairs. The runs returned the published lower bounds without improvement.

## Structural restrictions

A hypothetical 42-block packing on 30 points has replication seven at every point. Its uncovered pairs form a matching, so the design is equivalent to a 5-GDD of type $2^{15}$. To see the converse, a 5-GDD of that type covers all four pairs between each two groups of size two, so it has $4\binom{15}{2}/10=42$ blocks. This parameter is listed as a possible exception in the 5-GDD spectrum. [Forbes, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf).

In a 32-block packing on 27 points, the degree deficits from six sum to two. Its uncovered-pair graph has degree two everywhere except one vertex of degree ten or two of degree six. In a 70-block packing on 39 points, the deficits from nine sum to one, so its uncovered-pair graph has degree two everywhere except one vertex of degree six.

For a hypothetical 32-block packing on 27 points, the involution orbit counts restrict the number of fixed points to $1,3,5,$ or $7$. Run `python tools/packing_27_involution_counts.py` from the repository root to reproduce this restriction. The checker enumerates necessary block-orbit, replication, and uncovered-pair counts for every placement of the two units of replication deficit. A surviving count is compatible with those numerical conditions alone.
