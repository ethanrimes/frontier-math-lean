# frontier-math-lean

A research project for surveying open problems, searching for exact certificates, and verifying mathematical results in Lean.

## Further OEIS questions proved in Lean

**Two Hamiltonian paths force a long alternating path.** For every pair of Hamiltonian paths on the same $n$ vertices, one blue and one red, a simple path with alternating colors reaches more than $r+1$ vertices whenever $n>2\cdot5^r$. This answers Alejandro Lizardi's main open question about divergence and leaves the proposed $\Theta(\sqrt n)$ rate open. [Original question](https://oeis.org/A397816) · [Proof](research/oeis-a397816.md) · [Lean theorem](FrontierMath/OeisA397816.lean)

| Question | Result | Proof |
|---|---|---|
| [A391636](https://oeis.org/A391636) · Which integers are fixed by the digit-deletion sum? | Exactly $0$, $36\cdot10^k$, and $1314\cdot10^k$ for $k\ge0$. | [Argument](research/oeis-a391636.md) · [Lean](FrontierMath/OeisA391636.lean) |
| [A394429](https://oeis.org/A394429) · Can the digit map have cycles longer than six? | There are infinitely many cycles of exact length seven. Each number in the first constructed cycle has 285,146 digits. | [Construction](research/oeis-a394429.md) · [Lean](FrontierMath/OeisA394429.lean) |
| [A396959](https://oeis.org/A396959) · Can further prime-factor gaps occur in shifted Pythagorean triples? | Five further values of $s$ occur: 5, 10, 12, 15 and 20. They give target hypotenuses 37, 53, 65, 73 and 97 respectively. | [Witnesses](research/oeis-a396959.md) · [Lean](FrontierMath/OeisA396959.lean) |
| [A398342](https://oeis.org/A398342) · Must every smaller prime factor of the least term divisible by $p$ divide $p-1$? | The least term divisible by 107 has a prime factor below 107 that fails to divide 106. The proof uses the original divisor-radical sum. | [Argument and interpretation](research/oeis-a398342.md) · [Lean](FrontierMath/OeisA398342.lean) |
| [A399610](https://oeis.org/A399610) · Are there infinitely many terms? | Yes. A Pell recurrence constructs a term above every bound with both neighboring integers composite. One term is 64,129,416,966. | [Argument](research/oeis-a399610.md) · [Lean](FrontierMath/OeisA399610.lean) |
| [A399084](https://oeis.org/A399084) · What are the lengths of the maximal decreasing runs? | Five initial singletons are followed by runs of lengths $m,1,m,1$ for each $m=2,3,\ldots$. | [Argument](research/oeis-a399084.md) · [Lean](FrontierMath/OeisA399084.lean) |
| [A402613](https://oeis.org/A402613) · How fast do the triangular inventory row sums grow? | Their order is $\Theta(n^2)$. Explicit two-sided bounds leave open whether the ratio to $n^2$ converges. | [Argument](research/oeis-a402613.md) · [Lean](FrontierMath/OeisA402613.lean) |

## The least odd term of OEIS A401272

Bernard Schott asked for the least odd number in a sequence of minimum sums of distinct abundant numbers. It is **118,965**, attained at index **239**. The Lean proof gives a representation, rules out every smaller eligible sum at that index, and proves the lower bound for every odd term in the infinite sequence. The OEIS entry recorded an upper bound of 159,075. [Original question](https://oeis.org/A401272) · [Lean theorem](FrontierMath/OeisA401272.lean) · [Proof and reproduction](research/oeis-a401272.md)

## Wilson’s primorial-ratio conjecture

For each positive integer $k$, some product of consecutive primes beginning at the least prime at least $k$ has A251758 value $k$. The proof bounds the change when adjoining one prime, uses explicit prime estimates to show that a prefix crosses the desired threshold, and checks the finite range with exact integer arithmetic. This broader existence result is independent of finding the earliest input with value 8. Lean verifies the [insertion bounds](FrontierMath/OeisA251758Insertion.lean) and the [floor-crossing criterion](FrontierMath/OeisA251758Steps.lean). The proof combines these ideas with a computational check and published estimates. [Proof](research/oeis-a251758-primorial-ratios.md) · [Finite check](tools/check_a251758_ratios.py).

## Lean verification of OEIS A251758

The first occurrence of 8 in OEIS A251758 is **35,336,848,261**. Pablo Santana Torres published a Lean proof on November 25, 2026. Our independent proof uses a finite certificate over 333 exponent patterns. [Earlier proof](https://github.com/pablodrake/oeis-a251758)

For $n\ge2$, the sequence divides $n^2$ by the sum of products of consecutive divisors of $n$, rounding down. The proof replaces the ordered prime factors of a hypothetical smaller solution with the smallest available primes. This reduces the exclusion of every smaller input to a finite list. Lean checks the reduction, every pattern, and the value at the proposed first occurrence. [Formal proof](FrontierMath/OeisA251758.lean) · [Mathematical proof and provenance](research/oeis-a251758.md) · [Original question](https://oeis.org/A251758).

## Verify

Install [Elan](https://github.com/leanprover/elan). The repository pins Lean in `lean-toolchain`.

```sh
lake build
python3 tools/check_a401272.py
python3 tools/check_a251758.py
python3 tools/check_a251758_ratios.py
```

The A401272 and A251758 certificates use kernel reduction. The Python scripts reproduce their finite computations independently.

## Research record

- The [survey](research/survey.md) links the [source inventory](research/catalog.csv), records priorities, and summarizes the Sol screening and Astra investigations.
- For Erdős #677, the [gap argument](research/erdos-677-gap.md) proves a necessary gap greater than $k^{13/8}$ for sufficiently large block length $k$, improving the published exponent of $3/2-\eta$. The note also gives a quantitative bound on the gcd of two block LCMs. Lean verifies the [difference-window divisibility](FrontierMath/LcmWindow.lean) that underlies both estimates.
- For OEIS A352178, explicit sets of 117 and 248 integers give 358 and 885 pairs with power-of-two sums, improving the construction table linked by OEIS by one and two pairs respectively. [Constructions and prior bounds](research/power-sum-pairs.md)
- The [Q9 snake searches](tools/snake_search.md) exhaust two specified neighborhoods of 1,173 published seeds. The record of 191 edges stands after these searches.
- The [weight-five packing experiments](research/packings.md) use published lower-bound witnesses and a seeded local search for larger constructions.
