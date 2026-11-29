# Infinitely many terms of OEIS A397524

For every integer $t\ge5$, set
$$
k_t=\frac{94\cdot10^{2088t+1380}-1951\cdot10^{225t+153}
-1389\cdot10^{144t+121}-855}{3}.
$$
The number $k_t$ ends in 5. If $s$ denotes the sum of the decimal digits, then
$$s(k_t^2)=s(k_t^3)=s(k_t^4)=27945t+18442.$$
These sums increase strictly with $t$, so the family contains infinitely many distinct terms. The OEIS entry asks whether infinitely many terms remain after excluding multiples of 10. [OEIS A397524](https://oeis.org/A397524)

## Decimal block proof

Let $M=3k_t$. The numerator is positive for $t\ge5$ from the leading term and the gaps between exponents. Its coefficients sum to $-4101$, so $3\mid M$. Since $M\equiv-855\equiv5\bmod 10$, the quotient $k_t$ ends in 5.

For a power $d\in\{2,3,4\}$, expand $M^d=\sum_i C_i10^{E_i(t)}$, ordered by increasing exponent. The three exponent rates 2088, 225 and 144 are multiples of nine. The certificate checks that the monomial exponents are strictly ordered by their rates and that consecutive gaps are at least 33 at $t=5$. The same order holds throughout the family.

Set $Q=3^d$. Normalize the signed coefficients by borrowing from the next block. In low-to-high order start with $b_0=0$ and use $b_{i+1}=1$ if $C_i-b_i<0$, and $b_{i+1}=0$ otherwise. For a gap $g=E_{i+1}(t)-E_i(t)$ the normalized block is $C_i-b_i+b_{i+1}10^g$. Its width accommodates its value. To divide by $Q$, process the normalized numerator from high to low. If $r_{i+1}$ is the remainder above block $i$, the quotient block is
$$
D(g)=\left\lfloor\frac{L10^g+C_i-b_i}{Q}\right\rfloor,\qquad
L=r_{i+1}+b_{i+1}.
$$
Because $10^9\equiv1\bmod Q$ and the gaps have constant residues modulo nine, the remainders depend only on the block index.

Write $g=w+9m$ with $w=27+(g\bmod9)$ and let $R=L(10^9-1)/Q$. Then
$$D(g)=10^w R(1+10^9+\cdots+10^{9(m-1)})+D(w).$$
The certificate checks $0\le R<10^9$ and $0\le D(w)<10^w$. The first term places $m$ copies of the nine-digit block $R$ above the $w$ digits of $D(w)$, counting leading zeros in each block. Thus $s(D(g))=m\,s(R)+s(D(w))$. The growth per unit increase in $t$ is the gap's growth divided by nine, times $s(R)$.

Adding the leading quotient and all quotient blocks gives the same two totals for each power.

| Power | Quotient blocks below the leading quotient | Digit sum at $t=5$ | Growth per step |
| ---: | ---: | ---: | ---: |
| 2 | 9 | 158167 | 27945 |
| 3 | 19 | 158167 | 27945 |
| 4 | 34 | 158167 | 27945 |

## Verification

Lean checks the four signed polynomial expansions and the exact decimal carries. Its generic block theorem verifies the quotient identity and digit-sum formula for every parameter. The final theorem, `infinite_digitSum_equal_powers`, uses `Nat.digits 10`. Its witness parameter is $u=t-5$. [Main theorem](../../FrontierMath/OeisA397524.lean) · [Block proof](../../FrontierMath/OeisA397524Blocks.lean) · [Decimal digit lemmas](../../FrontierMath/OeisA397524Digits.lean) · [Polynomial expansions](../../FrontierMath/OeisA397524Expansion.lean)

The main Lean theorem is `infinite_digitSum_equal_powers`. [Lean source](Proof.lean)

The independent Python verifier reconstructs the blocks from the multinomial coefficients, verifies the remainders and carries, and computes the three slopes and initial values. It also directly computes the digit sums at two parameters using integer exponentiation. [Independent verifier](../../tools/check_a397524.py)

```sh
python3 tools/check_a397524.py
lake build FrontierMath.OeisA397524
lake env leanchecker --fresh FrontierMath.OeisA397524
```

## Prior-publication check

On November 29, 2026, we searched the sequence ID, the exact three-power condition, simultaneous sums of digits of polynomial values, and public proof repositories. We found the OEIS open question and related work on other sets of exponents. A 2015 discussion studies equalities starting at the first power and gives a probabilistic argument. We found no public infinitude proof for the stated square, cube and fourth-power condition with a nonzero units digit. [OEIS source](https://oeis.org/A397524) · [Related discussion](https://math.stackexchange.com/questions/1103930/) · [Related digit-sum paper](https://arxiv.org/abs/1001.4170)

[A397524 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A397/A397524.seq)
