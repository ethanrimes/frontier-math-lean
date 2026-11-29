# A counterexample at the prime 107

On 6 September 2026 David A. Corneth asked whether an observation about odd primes through 59 persists for all odd primes. We interpret “any prime q < p” as referring to prime divisors q of the least term divisible by p. The unrestricted literal reading already fails at p = 7, and does not depend on the term. A398342 consists of positive integers n for which rad(n) divides the sum of rad(d) over the positive divisors d of n. [OEIS A398342](https://oeis.org/A398342)

**The least multiple of 107 in A398342 has a prime factor below 107 that does not divide 106.** To prove this, it suffices to exhibit a term B divisible by 107 and rule out every multiple of 107 at most B that has the proposed property.

If the prime factorization of n is the product of the prime powers p^e, then its divisor-radical sum is the product of the factors 1 + ep. Indeed, exponent zero contributes 1, and each of the e positive exponent choices contributes p. For B = 549400309952 = 2⁶ · 13⁴ · 53² · 107, these numerator factors are 13, 53, 107 and 108. Their product is 54 times rad(B). Thus B is a term.

Here is the obstruction used for smaller terms. Let S be any nonempty subset of the prime factors of n ≤ B, all at least 53. Write e for each prime's exponent, r for the size of S, and E for the product of its exponents. Their sum is at most 6 because 53⁷ > B. Thus E ≤ 9, as follows by maximizing the products of the partitions of 1 through 6. We have

$$
0 < \prod_{p\in S}(e+1/p)-E
\le E\big((54/53)^r-1\big)<1.
$$

For r ≤ 5, the final inequality follows from 9((54/53)⁵ − 1) < 1. When r = 6, every exponent is 1 and (54/53)⁶ < 2. Consequently the product of the primes in S cannot divide the product of their own numerator factors. The Lean proof establishes the same strict bound with integer arithmetic.

Suppose n ≤ B were a term divisible by 107 and every prime factor smaller than 107 divided 106. Its only possible prime factors below 107 would be 2 and 53. Take S to consist of all its odd prime factors. At least one of these primes must divide the numerator factor 2a+1, where a is the exponent of 2, possibly zero. Since 2³⁹ > B, we have a ≤ 38, hence 2a+1 ≤ 77. The only possibility is 53, forcing a = 26. The exponent of 53 is then exactly one, because 2²⁶ · 53² · 107 > B.

Now take S to consist of all prime factors at least 107. It contains 107. One of its members would have to divide one of the two remaining numerator factors, 53 and 54. Both are smaller than 107. This contradiction proves the claim about the least multiple. The argument does not require identifying that least multiple.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA398342`. The principal declaration is `divisor_sum_counterexample`. [Lean source](Proof.lean)

[A398342 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A398/A398342.seq)
