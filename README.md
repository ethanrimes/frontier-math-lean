# frontier-math-lean

A research project for surveying open problems, searching for exact certificates, and verifying mathematical results in Lean.

## Wilson’s primorial-ratio conjecture

For each positive integer $k$, some product of consecutive primes beginning at the least prime at least $k$ has A251758 value $k$. The proof bounds the change when adjoining one prime, uses explicit prime estimates to show that a prefix crosses the desired threshold, and checks the finite range with exact integer arithmetic. This broader existence result is independent of finding the earliest input with value 8. Lean verifies the [insertion bounds](FrontierMath/OeisA251758Insertion.lean) and the [floor-crossing criterion](FrontierMath/OeisA251758Steps.lean). The proof combines these ideas with a computational check and published estimates. [Proof](research/oeis-a251758-primorial-ratios.md) · [Finite check](tools/check_a251758_ratios.py).

## Lean verification of OEIS A251758

The first occurrence of 8 in OEIS A251758 is **35,336,848,261**. Pablo Santana Torres published a Lean proof on November 25, 2026. Our independent proof uses a finite certificate over 333 exponent patterns. [Earlier proof](https://github.com/pablodrake/oeis-a251758)

For $n\ge2$, the sequence divides $n^2$ by the sum of products of consecutive divisors of $n$, rounding down. The proof replaces the ordered prime factors of a hypothetical smaller solution with the smallest available primes. This reduces the exclusion of every smaller input to a finite list. Lean checks the reduction, every pattern, and the value at the proposed first occurrence. [Formal proof](FrontierMath/OeisA251758.lean) · [Mathematical proof and provenance](research/oeis-a251758.md) · [Original question](https://oeis.org/A251758).

## Verify

Install [Elan](https://github.com/leanprover/elan). The repository pins Lean in `lean-toolchain`.

```sh
lake build
python3 tools/check_a251758.py
python3 tools/check_a251758_ratios.py
```

The Lean certificate uses kernel reduction and uses no proof produced by the Python script. The Python script independently reproduces the finite computation with exact integer arithmetic.

## Research record

- The [survey](research/survey.md) links the [source inventory](research/catalog.csv), records priorities, and summarizes the Sol screening and Astra investigations.
- For Erdős #677, the [gap argument](research/erdos-677-gap.md) proves a necessary gap greater than $k^{13/8}$ for sufficiently large block length $k$, improving the published exponent of $3/2-\eta$. The note also gives a quantitative bound on the gcd of two block LCMs. Lean verifies the [difference-window divisibility](FrontierMath/LcmWindow.lean) that underlies both estimates.
- The [Q9 snake searches](tools/snake_search.md) exhaust two specified neighborhoods of 1,173 published seeds. The record of 191 edges stands after these searches.
- The [weight-five packing experiments](research/packings.md) use published lower-bound witnesses and a seeded local search for larger constructions.
