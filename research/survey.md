# Open problem survey

The [results tables](../README.md) track solved questions and partial results added after the initial screening. Each links to the original question and the current problem folder.


Checked November 29, 2026. The [catalog](catalog.csv) is a mechanical inventory of overlapping sources. Open labels guide screening. Each selected claim needs a fresh status and statement check before claiming a resolution.

| Source | Inventory and filter |
| --- | --- |
| Erdős Problems | 1,221 records. The registry labels 570 open and identifies an additional 29 as falsifiable and 9 as verifiable. Exclude entries with published resolutions and read the current discussion for selected targets. |
| Formal Conjectures | 1,908 matched `category research open` annotations at the pinned revision. Check the precise Lean statement and compare it with the original source. |
| FrontierMath Erdős | 68 benchmark statements. Epoch's public page reports 17 solved. The CSV includes the linked Erdős record's status, which can vary from the benchmark statement's status. |
| FrontierMath Open Problems | Epoch advertises 50 problems. Screened public descriptions for exact constructive tasks. Targets with numerical or black-box verification have lower priority for this Lean project. |
| OEIS Open | 492 benchmark conjectures. The CSV flags matches to published scores. Recheck the exact statement because alternate benchmark IDs and different conjectures on the same sequence can obscure matches. |
| Brouwer's tables and Leaps in Bounds | Exact one-unit gaps and record targets from the shortlist. Check whether a construction settles the optimum or improves a lower bound. |

Catalog source snapshots are [Erdős registry data](https://github.com/teorth/erdosproblems/blob/dcb11dab7ef8f64278dd11980b3c5cbc6bea4013/data/problems.yaml), [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/04b019a1a11dc6009ab6700eb41f5834be40fc3c) and [Epoch results](https://github.com/epoch-research/LeanOpenProblems-results/tree/cbb7cb657f24157d9ebb7640ec50bd35bad78ad8). The benchmark curators describe the [Erdős roster](https://epoch.ai/benchmarks/frontiermath-erdos), [constructive targets](https://epoch.ai/frontiermath/open-problems) and [OEIS evaluation](https://arxiv.org/abs/2608.11941).

## Research selection

The first pass screened statement shape, available exact verification and published progress. Dedicated Sol investigations covered the user's coding, graph and number-theory shortlist and screened about 200 OEIS Formal Conjectures entries. GPT-6.2 Astra then worked on tighter coding reductions, Erdős #677 and Lean verification of the leading OEIS target.

| Target | Work and outcome |
| --- | --- |
| **OEIS A401272** | The least odd term is 118,965 at index 239. Distinct-summand lower bounds reduce the infinite question to short intervals and explicit witnesses, all checked in Lean. Sol found the witness and exclusion, and Astra independently reviewed the argument. [Proof](oeis-a401272.md) |
| **Wilson’s primorial-ratio conjecture for A251758** | Every positive value occurs at a product of consecutive primes beginning at the least prime at least that value. The proof combines a no-skip argument and Dusart’s estimates with a 33,608-pair integer check. The full proof is written out. [Proof](oeis-a251758-primorial-ratios.md) |
| **OEIS A251758** | The first occurrence of 8 reduces to an exact certificate on compressed prime factors. The existing accepted OEIS Open benchmark proof explicitly skips value 8. The novelty check found an earlier exact Lean proof by Pablo Santana Torres, despite the upstream open labels. [Prior proof](https://github.com/pablodrake/oeis-a251758) [Original question](https://oeis.org/A251758) |
| **Erdős #677** | Grouping large prime divisors by their multiples in two intervals rules out a gap at most $k^{13/8}$ for sufficiently large block length $k$. The exact difference-LCM divisibility is formalized. [Proof note](erdos-677-gap.md) |
| A(27,8,5) | A 32-block packing must have a 2-group of coordinate automorphisms and share at most 21 blocks with any relabeling of the published 31-block seed. [Proof and search](../problems/packing-27-8-5/) [Bounds](https://aeb.win.tue.nl/codes/Andw.html#d8) |
| A(30,8,5) | A 42-block packing would partition its uncovered pairs into a perfect matching. The design is a 5-GDD of type $2^{15}$, a possible exception in the existence theorem. Counting and exhaustive searches exclude every nonidentity coordinate automorphism of a hypothetical 42-block packing. [Proof and checkers](../problems/packing-30-8-5/) [5-GDD spectrum](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf) |
| A(39,8,5) | Solved. An order-three construction fixing nine coordinates gives 70 words and meets the Johnson bound. Lean proves the optimum in the binary Hamming metric. [Certificate and proof](../problems/packing-39-8-5/) · [Previous bound](https://aeb.win.tue.nl/codes/Andw.html#d8) |
| Q9 snake | Exact surgery searches exhausted two neighborhoods over 1,173 published seeds. No path of at least 192 edges appeared in these neighborhoods. [Reproduction](../tools/snake_search.md) |
| Erdős #699 | The hypothesis asks for a prime $p\ge i$ common to two binomial coefficients. Existing computation and partial results make another direct search low priority. Check author claims and exact hypotheses before adopting any remaining regions. [Problem discussion](https://www.erdosproblems.com/699) |
| Erdős #128 | Graphs admitting a homomorphism to $C_5$ have the conjectured sparse half by a direct weighted argument. Existing results cover this class. For larger templates, an optimum can be found among allocations with at most one partially used part by varying two partial coordinates along a line. [Known partial results](https://arxiv.org/abs/2104.09406) |
| Hall ratio greater than 100 | Exact witness verification reduces to $x>10000\lvert y^2-x^3\rvert^2$ with positive difference. Prioritize only once a viable Pell-family or modular search improves on the record regime. [Target](https://epoch.ai/frontiermath/open-problems/small-diophantine) |
| OEIS A135508 | A counterexample at prime $p$ requires $p-2$ composite and coprime to the recurrence state just before step $p-2$. Exact screening through step 30,000 found none. [Sequence](https://oeis.org/A135508) |
| OEIS A210186 | The least missing primorial-sum divisor must be tested against composite moduli. A modular sieve is natural, but minimality makes a brute-force certificate grow quickly. [Sequence](https://oeis.org/A210186) |
| OEIS A231830 | Squarefreeness counterexamples can use a quadratic prime divisor and a short recurrence checked modulo its square. Discovery remains open. [Sequence](https://oeis.org/A231830) |
| OEIS A195441 | The known prime digit-sum characterization replaces Bernoulli-polynomial arithmetic. A proof that the list is exhaustive still needs a uniform exclusion. [Sequence](https://oeis.org/A195441) |
| OEIS A245212 | The sum over all divisors of $d\tau(d)$ is multiplicative. The defining equality becomes a comparison of three multiplicative functions with explicit prime-power factors. [Sequence](https://oeis.org/A245212) |
| OEIS A399995 | The pair-counting recurrence makes an exact counterexample simple to verify. The search needs to compute term multiplicities efficiently as values grow. [Sequence](https://oeis.org/A399995) |
| OEIS A107247 | A candidate prime obtained from an incorrect recurrence initialization was discarded after checking the indexed statement against the official terms. With the corrected recurrence no further probable prime appeared through index 1,200. [Sequence](https://oeis.org/A107247) |

The harder structural or analytic conjectures remain in the inventory. Time spent on concrete certificates and exact reductions is an assessment of the prospects of these approaches in this run.

## Candidates set aside after checking earlier proofs

| Candidate | Prior result used in screening |
|---|---|
| A397790, uniqueness of the nearest prime square | The entry includes Jianing Song's July 13, 2026 Gaussian-integer argument excluding ties. The question about squaring the nearest prime is a separate conjecture. [Dated source](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A397/A397790.seq) |
| A402341, valuation of the central coefficient | A public Lean proof of the stated valuation was available before this search. [Prior proof](https://www.trureturing.org/research/oeis-a402341-hussain-central-coefficient-valuation/) |
| A383391, consecutive integers with abundant squares | Arbitrarily long runs of consecutive abundant numbers are classical. A run of five supplies four beginning at an odd index, and positive multiples of an abundant number are abundant. [Original entry](https://oeis.org/A383391) · [Erdős's result and reference](https://encyclopediaofmath.org/wiki/Abundant_number) |
