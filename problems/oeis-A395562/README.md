# Fixed points of OEIS A395562

**The only fixed points are 1, 2, and 12.** They correspond to the perfect powers 1, 4, and 81. The sequence lists the sum of the distinct positive integer roots of the $n$th perfect power, taking roots of exponent greater than 1. OEIS asked if the three fixed points it found through $2^{40}$ were the only ones. [Original question](https://oeis.org/A395562) · [Perfect-power ordering](https://oeis.org/A001597)

## Rank and root sum

For $x>1$, put $R_j=\lfloor x^{1/j}\rfloor$, $X_j=x^{1/j}$, and $L=\log_2 x$. Let $P(x)$ be the number of perfect powers at most $x$, including 1. If $x$ is a perfect power, let $e$ be the greatest common divisor of its nonzero prime factorization exponents. Then $x=b^e$ for an integer $b\ge2$, and its exact integer roots correspond to divisors $j\ge2$ of $e$. Distinct such $j$ give distinct roots for $x>1$, so their sum is
$$
S(x)=\sum_{\substack{j\mid e\\j\ge2}}R_j.
$$

Every perfect power other than 1 is a $p$th power for some prime $p\le L$. The intersection of powers for a collection of distinct primes consists of powers with exponent equal to their product. This follows by testing divisibility of each prime factorization exponent. Inclusion-exclusion, applied to powers other than 1 and then adding 1, gives the exact rank
$$
P(x)=1-\sum_{2\le j\le L}\mu(j)(R_j-1).
$$
In particular, the two small-prime unions give
$$
P(x)\ge R_2+R_3-R_6,\qquad
P(x)\ge R_2+R_3+R_5-R_6-R_{10}-R_{15}.
$$
In the second inequality the sizes of the square, cube, and fifth-power sets give the right-hand side plus $R_{30}$. An upper bound is $R_2+R_3-R_6+\sum_{5\le p\le L,\ p\ {\rm prime}}(R_p-1)$, obtained by adding the other prime-power sets to the square-cube union.

## Excluding large values

The thresholds below apply to $L$. Each strict inequality in the last column implies the indicated sign for $P(x)-S(x)$.

| Maximal exponent $e$ | Threshold $T$ | Sign | Sufficient inequality for $L\ge T$ |
| --- | ---: | ---: | --- |
| $e$ odd | 42 | $+$ | $X_2-1>L X_3$ |
| $2\mid e,\ 3\nmid e$ | 36 | $+$ | $X_3-1>X_4+X_5+X_6+L X_7$ |
| $12\mid e$ | 42 | $-$ | $X_4-1>X_5+X_7+L X_{11}$ |
| $30\mid e,\ 4\nmid e$ | 54 | $-$ | $2(X_6-1)>X_7+X_{11}+X_{13}+X_{17}+L X_{19}$ |
| $6\mid e,\ 4\nmid e,\ 5\nmid e$ | 72 | $+$ | $X_5-1>2X_6+X_7+X_9+X_{10}+X_{11}+X_{15}+L X_{13}$ |

For odd $e$, $P(x)\ge R_2$ and every root in the sum has index at least 3. When $2\mid e$ and $3\nmid e$, cancel $R_2$ against the square-cube union. The only divisors still possible below 7 are 4 and 5, and the union loses $R_6$. When $12\mid e$, the root sum includes $R_2,R_3,R_4,R_6$. The first two cancel against the rank upper bound, and $R_4$ alone exceeds the upper bound for primes at least 5. When $30\mid e$, the root sum includes $R_2,R_3,R_5,R_6$. After cancellation only the positive contributions of primes at least 7 remain, and the two losses of $R_6$ dominate them. Finally, when $6\mid e$ but $4,5\nmid e$, compare with the square-cube-fifth union. Cancel $R_2,R_3$ and subtract $R_6$ from the root sum. The union itself loses $R_6,R_{10},R_{15}$. The only further root indices below 13 are 7, 9, and 11. In each bound a tail with indices at least $j$ contributes at most $L X_j$.

For the numerical inequalities, divide each row by its leading $X_a$, where $a$ is respectively $2,3,4,6,5$, and move the floor loss to the right. A ratio $X_j/X_a=2^{-(1/a-1/j)L}$ is decreasing for $j>a$. A tail ratio $L X_j/X_a$ is also decreasing on $[T,\infty)$. In all five rows $\delta T>2$ for the tail exponent gap $\delta=1/a-1/j$, so $\delta L\log 2>1$ and the derivative is negative. Here $\log 2>1/2$ follows by integrating $1/t$ from 1 to 2. At $L=T$ use the elementary bound $2^{-z}\le 2^{-\lfloor z\rfloor}$. This gives the following exact rational upper bounds on the normalized right-hand sides, in table order:
$$
\begin{array}{c|l|c}
a & \text{upper bound including floor loss} & \text{required bound}\\ \hline
2 & 2^{-21}+42/128 & <1\\
3 & 2^{-12}+1/8+1/16+1/64+36/64 & <1\\
4 & 2^{-10}+1/4+1/16+42/64 & <1\\
6 & 2/512+1/2+1/16+1/16+1/32+54/64 & <2\\
5 & 2^{-14}+1/2+1/16+1/64+1/128+1/128+1/512+72/256 & <1
\end{array}
$$

The case $e=6$ admits the smaller cutoff $T=48$ used in the enumeration. Its only root indices are 2, 3, and 6. The square-cube-fifth bound therefore gives a positive difference whenever $X_5-1>2X_6+X_{10}+X_{15}$. At $L=48$, divide by $X_5$ to bound the right-hand side including the floor loss by $2/3+1/16+1/64+1/512<1$. The first bound uses $2^{8/5}>3$, which follows from $256>243$. All four ratios decrease as $L$ increases.

## Finite classification

For maximal exponent $e=2$, $x=b^2$ has root sum $b$. The case $b=2$ gives rank 2, and for $b\ge3$ the nonsquare cube 8 is counted in addition to the $b$ squares. For $e=3$, the root sum is $b$. There are at least $b$ squares at most $b^3$, and $b^3$ itself is not a square because the exponent is maximal. The exceptional argument $x=1$ has rank and root sum both 1.

For $e\ge4$, it suffices to check $4\le e\le72$ and $2\le b\le \lfloor(2^T)^{1/e}\rfloor$ using $T=48$ for $e=6$ and the threshold in the table for every other $e$. This checks every remaining maximal-exponent representation and also allows redundant nonmaximal representations. For each of the 1,318 tested pairs $(e,b)$, the certificate evaluates the Möbius rank and sums the roots it finds by testing $R_j^j=x$, both for $2\le j\le72$. Only $x=81$ passes. Its rank is 12, and its two proper roots are 3 and 9. Lean proves the rank formula, verifies the large-value exclusions with integer bounds on dyadic intervals, and checks the finite enumeration in the kernel. [Full Lean proof](../../FrontierMath/OeisA395562.lean) · [Lean root search](../../FrontierMath/OeisA395562Root.lean) · [Lean finite check](../../FrontierMath/OeisA395562Finite.lean)

The one-based index is formalized by taking the $(n-1)$th element of the zero-based increasing enumeration of positive perfect powers. Its rank is exactly $n$, so the classification by value gives precisely the fixed indices of the stated sequence. [Lean rank and roots](../../FrontierMath/OeisA395562Rank.lean) · [Rank inequalities](../../FrontierMath/OeisA395562RankBounds.lean) · [Index correspondence](../../FrontierMath/OeisA395562Index.lean) · [Fixed-point theorem](../../FrontierMath/OeisA395562.lean)

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA395562`. The principal declaration is `fixed_points`. [Lean source](Proof.lean)

[A395562 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A395/A395562.seq)
