# Extending the 31-block seed

Every 32-block packing shares at most 21 blocks with any relabeling of the supplied seed. The exhaustive search found no extension among all 31,621,024 deletion sets of sizes zero through nine, including 20,160,075 of size nine.

For each deletion count r, the checker tests whether a packing of size 32 has exactly 31−r blocks in common with the supplied 31-block packing. The resulting intersection bound also applies after an arbitrary permutation of the points, since applying its inverse to the proposed 32-block packing gives a candidate in the original labeling. Packings with smaller intersection require separate analysis.

The search enumerates all five-element point sets outside the seed. For each it records every seed block sharing at least two points. Given a set D of r deleted seed blocks, a candidate is compatible with every retained block exactly when all its recorded blocks belong to D. The checker partitions the recorded blocks by seed indices 0–14 and 15–30 to accelerate this subset test. It visits every possible D of the given size.

An extension requires r+1 mutually compatible candidates. The recursive search branches on the first candidate in an ordered solution and keeps each later compatible candidate. It prunes when too few candidates remain, or when a greedy partition into fewer than the current target number of classes of mutually incompatible blocks proves the current target unattainable (the target decreases at each recursive step).

Run from this folder with a C++20 compiler:

```sh
c++ -O3 -std=c++20 check_seed_trades.cpp -o /tmp/check_seed_trades
/tmp/check_seed_trades ../../data/packing-27-31.txt 0 9
```
