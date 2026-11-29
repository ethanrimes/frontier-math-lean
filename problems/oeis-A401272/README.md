# The least odd term of OEIS A401272

**The least odd term is 118,965, attained at index 239.** Bernard Schott defines $a(n)$ as the smallest abundant number that is a sum of $n$ distinct abundant numbers, and asks for its least odd term. A positive integer is abundant when its proper positive divisors sum to more than the integer. Ivan N. Ianakiev gave the upper bound 159,075 from the sum of the first 277 abundant numbers. [Original question](https://oeis.org/A401272) · [Source snapshot](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A401/A401272.seq)

## Why index 239 works

Let $P_j$ be the sum of the first $j$ abundant numbers, with $P_0=0$. Sorting any $j$ distinct abundant numbers and comparing them term by term gives a lower bound of $P_j$ on their sum. The three values that matter here are

| $j$ | $P_j$ |
|---:|---:|
| 238 | 117,971 |
| 239 | 118,943 |
| 240 | 119,921 |

Start with the first 239 abundant numbers. Replace 968 by 990. The resulting 239 distinct abundant numbers sum to 118,965, whose proper divisors sum to 120,651. This proves the upper bound at index 239.

Suppose 239 distinct abundant numbers have a smaller sum $s$. Removing any one summand leaves 238 distinct abundant numbers. Each original summand is therefore at most $118964-P_{238}=993$. Also, 945 must be present. If it were missing, adding it would give 240 distinct abundant numbers with sum at most $118964+945=119909<P_{240}$.

The only odd abundant number at most 993 is 945. Thus $s$ is odd. It lies between 118,943 and 118,964, and direct divisor sums show that each of the eleven odd numbers in this interval is deficient or perfect. This proves $a(239)=118965$. [Index 239 lower bound](../../FrontierMath/OeisA401272Lower239.lean) · [Construction and divisor checks](../../FrontierMath/OeisA401272Bounds.lean)

## Why this is the global minimum

For $1\le n\le230$, an odd sum requires at least one odd abundant summand, which is at least 945. The sum is at least $945+P_{n-1}$. For each of these indices the certificate gives a smaller even abundant sum consisting of the first $n-1$ even abundant numbers and one further abundant number. Lean checks distinctness, abundance and the strict inequality for every index.

For $231\le n\le238$, the same construction gives an abundant upper bound $U_n$ for the minimum. Lean checks that the entire interval from $P_n$ through $U_n$ contains no odd abundant number. For every $n\ge240$, the sum of any 240 of the summands already reaches $119921$. The three index ranges and the result at 239 exhaust the positive indices. [Formal bounds](../../FrontierMath/OeisA401272Bounds.lean)

## Formal statement and reproduction

The main theorem states that 118,965 is the minimum at index 239, that it is odd, and that every odd term at every positive index is at least 118,965. Its public definition allows arbitrary lists of distinct summands and defines abundance directly from the proper divisors. The proof shows that the faster divisor-pair computation gives exactly the same sum-of-divisors test. [Main theorem](../../FrontierMath/OeisA401272.lean) · [Divisor-pair equivalence](../../FrontierMath/OeisA401272Divisors.lean)

A minimum exists at every positive index. The distinct numbers $12,24,\ldots,12n$ and their sum are all positive multiples of 12. For $12h$ the proper divisors $h,2h,3h,4h,6h$ alone sum to $16h$. Lean also proves uniqueness of each minimum and states the answer for the resulting sequence function. [Sequence theorem](../../FrontierMath/OeisA401272Total.lean)

An independent Python computation finds the exact first 239 terms. It sieves proper-divisor sums, then uses subset-sum dynamic programming for sums up to 64 above each $P_n$. Each of the first 239 minima has a witness inside its window. The least possible sum with 240 summands gives the same bound on all later terms. [Reproduction script](../../tools/check_a401272.py)

```sh
lake build FrontierMath.OeisA401272Total
lake env leanchecker --fresh FrontierMath.OeisA401272Total
python3 tools/check_a401272.py
```

## Prior-publication check

On November 29, 2026 the OEIS entry still asked the question. Before formalization we searched for the sequence ID, Schott's question in words, the exact value together with its index, and references to Ianakiev's bound. Searches of mathematical sources, public repositories, Left to Solve and OEIS Open turned up the upper bound and independent lists containing 118,965 as an odd abundant number. We found no earlier public determination of this minimum. [OEIS A401272](https://oeis.org/A401272) · [Odd abundant numbers, OEIS A005231](https://oeis.org/A005231)

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA401272Total`. The principal declaration is `least_odd_sequence_value`. [Lean source](Proof.lean)
