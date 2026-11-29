# frontier-math-lean

A research project for surveying open problems, searching for exact certificates, and verifying mathematical results in Lean.

## Lean verification of OEIS A251758

The first occurrence of 8 in OEIS A251758 is **35,336,848,261**. Pablo Santana Torres published a Lean proof on November 25, 2026. Our independent proof uses a finite certificate over 333 exponent patterns. [Earlier proof](https://github.com/pablodrake/oeis-a251758)

For \(n\ge2\), the sequence divides \(n^2\) by the sum of products of consecutive divisors of \(n\), rounding down. The proof replaces the ordered prime factors of a hypothetical smaller solution with the smallest available primes. This reduces the exclusion of every smaller input to a finite list. Lean checks the reduction, every pattern, and the value at the proposed first occurrence. [Formal proof](FrontierMath/OeisA251758.lean) · [Mathematical proof and provenance](research/oeis-a251758.md) · [Original question](https://oeis.org/A251758).

## Verify

Install [Elan](https://github.com/leanprover/elan). The repository pins Lean in `lean-toolchain`.

```sh
lake build FrontierMath.OeisA251758
python3 tools/check_a251758.py
```

The Lean certificate uses kernel reduction and uses no proof produced by the Python script. The Python script independently reproduces the finite computation with exact integer arithmetic.

## Research record

- The [survey](research/survey.md) links the [source inventory](research/catalog.csv), records priorities, and summarizes the Sol screening and Astra investigations.
- For Erdős #677, the [gap argument](research/erdos-677-gap.md) proves a necessary gap greater than \(k^{13/8}\) for sufficiently large block length \(k\), improving the published exponent of \(3/2-\eta\). Lean verifies the [difference-window divisibility](FrontierMath/LcmWindow.lean) used in the proof. The analytic argument is written out in the note.
- The [Q9 snake searches](tools/snake_search.md) exhaust two specified neighborhoods of 1,173 published seeds. The record of 191 edges stands after these searches.
- The [weight-five packing experiments](research/packings.md) use published lower-bound witnesses and a seeded local search for larger constructions.
