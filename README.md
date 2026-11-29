# Frontier Math in Lean

This project searches public open problems for proofs and counterexamples. The tables track the exact question answered, its original source, the extent of Lean verification, and what remains open. Each problem folder contains the mathematical argument and a route to reproduce the result.

## Solved questions

| Problem and source | Result | Proof and verification |
|---|---|---|
| **Exact value of $A(39,8,5)$** · [Brouwer’s 69–70 table entry](https://aeb.win.tue.nl/codes/Andw.html#d8) | **70**. An explicit code has 70 binary words of weight five at pairwise Hamming distance at least eight, attaining the incidence upper bound. | [All 70 words, exact Lean theorem and independent verification](problems/packing-39-8-5/) |
| **Beatty sums and off-diagonal binomial maxima** · [Hasler’s A094350 observation](https://oeis.org/A094350) · [A276886](https://oeis.org/A276886) | A276886 contains every starred index of A094291. The additional terms have natural density $1/\sqrt5-2/5$, about 4.72% of all positive integers. | [Inclusion in Lean and written density proof](problems/oeis-A276886/) |
| **Angular point counts in triangles** · [OEIS A400474](https://oeis.org/A400474) | The conjectured formula $(n^2-4n+c)/3$ holds for every $n\ge3$, with $c$ determined by the residue modulo six. Balanced angle floors attain the maximum. | [Geometric proof and exact optimization in Lean](problems/oeis-A400474/) |
| **Description trees for the Gross–Witten–Wadia coefficients** · [Voloshyn, §3.7](https://arxiv.org/abs/2611.11670) · [OEIS A401900](https://oeis.org/A401900) | For every size, each absolute coefficient in A336110 counts trees with the proposed number of leaves and maximally labeled internal vertices. This also proves the tree–subset interpretation of A401900. | [Written proof and formal power-series comparison in Lean](problems/oeis-A401900/) |
| **Exact modulus for integer-weighted permutations** · [Kallat, Remark 36](https://arxiv.org/abs/2610.15849) | With $T=nk/\operatorname{rad}(\gcd(n,k))$, the modulus is $2T$ exactly when $4\mid n$, $4\mid k$ and $n+k>8$. In all other cases it is $T$. | [Written proof, Lean divisibility lemmas and independent computation](problems/kallat-integer-modulus/) |
| **Divisors with congruent powers** · [OEIS A386776](https://oeis.org/A386776) | The count equals two exactly at the primes. For every composite $n$ and every prime $p\mid n$, the proper divisor $n/p$ supplies a third solution. | [Proof in Lean](problems/oeis-A386776/) |
| **Fibonacci ties in a binomial maximum** · [OEIS A094291](https://oeis.org/A094291) · [A081009](https://oeis.org/A081009) | The off-diagonal pair ties its diagonal neighbor exactly at indices $F_{4r+3}-1$ for $r\ge0$. Together with the nonsquare maxima, these give all starred indices in the source. | [Classification in Lean](problems/oeis-A094291/) |
| **Alternating paths in two Hamiltonian paths** · [Lizardi's main open question](https://github.com/alejlizardi/Periapsis_papers/blob/88743c93101d3992957889e5101ba10abe848aca/union-two-hamiltonian-paths-v3/union_two_hamiltonian_paths_v3.tex#L1215-L1231) · [OEIS A397816](https://oeis.org/A397816) | The minimum possible longest alternating simple path tends to infinity. If $n>2\cdot5^r$, every pair of orders forces a path on more than $r+1$ vertices. The proposed order $\sqrt n$ remains open. | [Proof in Lean](problems/oeis-A397816/) |
| **Equal digit sums for squares, cubes and fourth powers** · [OEIS A397524](https://oeis.org/A397524) | An infinite family ends in 5. For its parameter $t\ge5$, all three digit sums equal $27{,}945t+18{,}442$. | [Construction and Lean proof](problems/oeis-A397524/) |
| **Consecutive largest proper divisors** · [OEIS A399610](https://oeis.org/A399610) | A Pell recurrence gives infinitely many terms with both neighbors composite. At $k=64{,}129{,}416{,}966$ the square roots are 211,874 and 203,042. | [Proof in Lean](problems/oeis-A399610/) |
| **Fixed points of the digit-deletion sum** · [OEIS A391636](https://oeis.org/A391636) | The fixed points are exactly 0 and the two families $36\cdot10^k$ and $1314\cdot10^k$, for $k\ge0$. | [Proof in Lean](problems/oeis-A391636/) |
| **Lucas digits of nonsquare binomial maxima** · [OEIS A094350](https://oeis.org/A094350) | An index belongs exactly when its greedy Lucas word ends in 1 or in $1010(0010)^k$ for $k\ge0$. This proves both directions of the proposed digit pattern. | [Classification in Lean](problems/oeis-A094350/) |
| **Lucas-odd sequence inclusion** · [OEIS A399306](https://oeis.org/A399306) | Every Lucas-odd integer belongs to A094350. The proof checks the original digit-deletion criterion and the maximum over all admissible binomial products. | [Inclusion in Lean](problems/oeis-A399306/) |
| **Cycles longer than six in a digit map** · [OEIS A394429](https://oeis.org/A394429) | There are infinitely many cycles of exact length seven. The numbers in the first constructed cycle each have 285,146 digits. | [Construction and Lean proof](problems/oeis-A394429/) |
| **Fixed points of the sum of roots of a perfect power** · [OEIS A395562](https://oeis.org/A395562) | The only fixed indices are 1, 2 and 12, corresponding to perfect powers 1, 4 and 81. A proof rules out all large inputs and reduces the rest to 1,318 pairs. | [Proof and finite check in Lean](problems/oeis-A395562/) |
| **Decreasing runs of a greedy sequence** · [OEIS A399084](https://oeis.org/A399084) | Five singleton runs are followed by the four lengths $m,1,m,1$ for every $m=2,3,\ldots$. The proof checks maximality and covers every index. | [Proof in Lean](problems/oeis-A399084/) |
| **Growth of inventory-triangle row sums** · [OEIS A402613](https://oeis.org/A402613) | The sums have order $\Theta(n^2)$. The explicit bounds leave open whether the ratio to $n^2$ converges. | [Proof in Lean](problems/oeis-A402613/) |
| **Least odd minimum sum of distinct abundant numbers** · [OEIS A401272](https://oeis.org/A401272) | The least odd term is 118,965, attained at index 239. The previously recorded upper bound was 159,075. | [Proof in Lean and independent computation](problems/oeis-A401272/) |
| **Additional gaps for shifted Pythagorean triples** · [OEIS A396959](https://oeis.org/A396959) | Five further values of $s$ occur. Values 5, 10, 12, 15 and 20 give target hypotenuses 37, 53, 65, 73 and 97. Infinitude remains open. | [Five witnesses verified in Lean](problems/oeis-A396959/) |
| **Smaller prime factors of the least eligible multiple** · [OEIS A398342](https://oeis.org/A398342) | For $p=107$ the least eligible multiple has a prime factor below $p$ that does not divide $p-1$. This disproves the prime-factor interpretation of the observation. | [Interpretation and Lean proof](problems/oeis-A398342/) |
| **Existence of linear-perfect numbers** · [OEIS A398713](https://oeis.org/A398713) | Both $T(8,3)$ and $T(5,6)$ exist. There is also a second $(2x+1)$-perfect integer besides 8. The exact minima of the first two cells remain open. | [Witnesses and primality proofs in Lean](problems/oeis-A398713/) |
| **First difference between two arithmetic sequences** · [OEIS A401730](https://oeis.org/A401730) · [A401732](https://oeis.org/A401732) | The sequences first differ at index **10**. The source already listed 50,726,876,775,575 as a difference. Lean proves it is the least difference and identifies the nine earlier common terms. | [Minimality proof in Lean](problems/oeis-A401730/) |
| **Wilson's primorial-ratio conjecture** · [OEIS A251758](https://oeis.org/A251758) | Every positive $k$ occurs on a product of consecutive primes beginning with the first prime at least $k$. | [Written proof, Lean lemmas and exact finite check](problems/oeis-A251758-primorial/) |

## Progress on problems that remain open

| Problem and source | What the project established | What remains |
|---|---|---|
| **Odd values of corrected Stern vectors** · [OEIS A400888](https://oeis.org/A400888) | A four-run column gives $a(15\cdot2^{s-1}-2)=s\gcd(s-2,10)$ for every $s\ge2$. This supplies every odd target greater than one in residue classes 1, 3, 5 and 9 modulo 10. | Attainment of all targets congruent to 7 modulo 10. [Construction in Lean](problems/oeis-A400888/) |
| **Equal LCMs of disjoint intervals** · [Erdős #677](https://www.erdosproblems.com/677) | For sufficiently large block length $k$, equality forces the starts to differ by more than $k^{13/8}$. The written argument improves the cited gap exponent. Lean verifies its difference-window divisibility lemma. | Existence of any equal-LCM pair. [Proof and comparison](problems/erdos-677/) |
| **Maximum number of power-of-two pair sums** · [OEIS A352178](https://oeis.org/A352178) | For 117 integers the lower bound in the source's construction table improves from 357 to 358 pairs. For 248 integers it improves from 883 to 885. Lean verifies both witnesses. | Matching upper bounds. [Constructions](problems/oeis-A352178/) |
| **Five-point packings on 30 points** · [Brouwer’s table](https://aeb.win.tue.nl/codes/Andw.html#d8) · [Forbes, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf) | Every hypothetical 42-block packing is asymmetric. The proof rules out coordinate automorphisms of every prime order using incidence counts and exhaustive checks. | Decide between 41 and 42 blocks. [Proof and exhaustive checks](problems/packing-30-8-5/) |
| **Five-point packings on 27 points** · [Brouwer's constant-weight code table](https://aeb.win.tue.nl/codes/Andw.html#d8) | Every hypothetical 32-block packing has a coordinate automorphism group of order a power of two. It shares at most 21 blocks with any relabeling of the published 31-block seed. | Decide between 31 and 32 blocks. [Symmetry exclusion](problems/packing-27-8-5/) |

## Survey and prior work

GPT-6.2 Sol screened candidates and searched for witnesses. GPT-6.2 Astra pursued selected problems and checked arguments. The [survey](research/survey.md) and [catalog](research/catalog.csv) record the broader search, including Erdős #128 and #699, the Hall-ratio target, the other weight-five packings, and the [nine-dimensional snake search](tools/snake_search.md). The register is updated with each published result. A completed subquestion is identified explicitly when a broader question remains open. Public search cannot establish priority over unpublished or unindexed work.

We found an existing public proof that the first occurrence of 8 in A251758 is 35,336,848,261. Pablo Santana Torres published it on November 25, 2026. Our earlier independent formalization is recorded for provenance. [Earlier public proof](https://github.com/pablodrake/oeis-a251758) · [Independent verification](research/oeis-a251758.md)

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan). From the repository root, run `lake build`. The repository pins the Lean and mathlib versions. For an individual proof, its folder gives the module name and any additional certificate check. For example:

```sh
lake build FrontierMath.OeisA397816
lake env leanchecker FrontierMath.OeisA397816
python3 tools/check_a398713.py
```
