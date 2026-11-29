# The fixed divisor of the weighted-permutation shift defect

For integer cycle weights $w=(w_1,w_2,\ldots)$, put $C_m(w)=\sum_{\sigma\in S_m}\prod_{c\text{ cycle of }\sigma} w_{|c|}$ and $C_0=1$. Define $D_{n,k}=C_{n+k}-C_nC_k$. For positive integers $n,k$, let $M(n,k)$ be the positive greatest common divisor of all integer values of $D_{n,k}$. Ahaan Kallat asked for this modulus in Remark 36 of *Universal Shift Congruences for Weighted Permutation Sequences*. His Theorem 34 determines the gcd of the polynomial coefficients, $T=nk/\operatorname{rad}(\gcd(n,k))$. The two gcds can differ. [Kallat, arXiv:2610.15849](https://arxiv.org/abs/2610.15849) · [OEIS A398564](https://oeis.org/A398564)

**Theorem.** The exact integer fixed divisor is
$$
 M(n,k)=
 \begin{cases}
  2T,&4\mid n,\ 4\mid k,\ n+k>8,\\
  T,&\text{otherwise}.
 \end{cases}
$$
For example, the exceptional behavior at $(4,8)$ persists for $(4,4r)$ for every $r\ge2$, whereas $(4,4)$ attains the coefficient content.

## Mixed supports

Split the labels into two sets of sizes $n$ and $k$. Let $Q_{i,j}$ be the weight polynomial of permutations of $i+j$ specified labels, $i$ of the first color and $j$ of the second, in which every cycle uses both colors. Every permutation counted by the defect has a unique nonempty union of mixed cycles. Choosing its two sets of labels gives
$$
 D_{n,k}=\sum_{i=1}^n\sum_{j=1}^k
  \binom ni\binom kj Q_{i,j} C_{n-i} C_{k-j}. \tag{1}
$$
Both $i!$ and $j!$ divide every coefficient of $Q_{i,j}$. Permuting just the first color by conjugation acts freely: a permutation of that color fixing a mixed permutation by conjugation fixes every cycle pointwise, since it fixes a point of the other color on every cycle. Interchange the colors for the other divisibility. This is the mixed-cycle stabilizer argument in Kallat's proof of Theorem 34, applied to the mixed support alone.

Write $v=v_p$, $a=v(n)$, $b=v(k)$. We discard out-of-range supports. When a polynomial or an integer is said to vanish modulo a power of $p$, divisibility is meant coefficientwise unless weights have already been assigned. Since $i\binom ni=n\binom{n-1}{i-1}$, every coefficient in the $(i,j)$ summand of (1) has valuation at least
$$
 a+b-v(i)-v(j)+\max(v(i!),v(j!)). \tag{2}
$$
If $i<j$, then $i\mid (j-1)!$, and (2) is at least $a+b$. The same holds after swapping $i,j$. On the diagonal $i=j=d$, the bound is $a+b+v((d-1)!)-v(d)$. Every composite $d>4$ divides $(d-1)!$: for two unequal factors greater than one, use both in the factorial, and for $d=h^2, h>2$, use $h$ and $2h<d$. Thus the only supports possibly visible modulo $p^{a+b}$ are $(p,p)$, and also $(4,4)$ if $p=2$. For $d=1$ the bound is $a+b$.

We also use $C_{m+p}(w)\equiv C_p(w)C_m(w)\pmod p$, and $C_p(w)\equiv w_1^p-w_p\pmod p$. These are the product shift and prime-value congruences of Kallat’s Theorem 1 and Section 4.1. Alternatively, conjugation by a $p$-cycle on $p$ distinguished labels leaves only permutations preserving those labels and commuting with that cycle. On those labels the identity and the $p-1$ nonidentity powers give $w_1^p+(p-1)w_p$. In particular, modulo two,
$$
 C_{2u}(w)\equiv (w_1+w_2)^u. \tag{3}
$$

## Primes dividing both indices

Suppose first that $p\mid n,k$ is odd. Set $w_1=w_{2p}=1$, with other weights zero. At the only surviving support $(p,p)$, the allowed mixed permutations are single $2p$-cycles, so $Q_{p,p}=(2p-1)!$ has valuation one. Also $v\binom np=a-1$, because $\binom{n-1}{p-1}\equiv 1\pmod p$ by its product formula. The corresponding valuation for $k$ is $b-1$. The residual $C$'s are both 1 modulo $p$ by the shift congruence. Hence this specialization has valuation exactly $a+b-1=v(T)$.

For $p=2$, write $c=a+b-1$, and let $x=w_2\bmod 2, z=w_4\bmod 2, g=(w_1+w_2)\bmod2$. With arbitrary integer weights, before evaluating modulo two the mixed polynomials at the two possible supports are
$$
 Q_{2,2}=2w_2^2+6w_4,
$$
$$
 Q_{4,4}=24w_2^4+432w_2^2w_4+576w_2w_3^2+1920w_2w_6+
  2304w_3w_5+1224w_4^2+5040w_8 .
$$
These identities follow by fixing a first-color label and choosing the other labels of its cycle. For $i,j>0$, the recurrence is
$$
 Q_{i,j}=\sum_{u=1}^i\sum_{v=1}^j
 \binom{i-1}{u-1}\binom jv(u+v-1)!w_{u+v}Q_{i-u,j-v},
$$
with $Q_{0,0}=1$ and positive monochromatic supports zero. Thus $Q_{2,2}/2$ and $Q_{4,4}/8$ both evaluate to $x+z$ modulo two.

For even $n$, $v_2\binom n2=a-1$. If $4\mid n$, then $v_2\binom n4=a-2$ since $\binom{n-1}3$ is odd. If $a=1$, a putative $(4,4)$ term has valuation at least $c+1$: the binomial coefficient is integral, strictly improving the lower bound $a-2=-1$, or the term is absent. Apply the same argument to $k$. Substituting into (1) and using (3) gives the following identity of **functions on integer weights**:
$$
 D_{n,k}(w)/2^c\equiv (x+z)
 \left[g^{(n+k-4)/2}
 + \mathbf 1_{4\mid n,\,4\mid k}\,g^{(n+k-8)/2}\right]\pmod2 . \tag{4}
$$
The second summand is omitted unless both indices are multiples of four. If it is absent, choose $g=1,x+z=1$. If $n=k=4$, choose $g=0,x+z=1$ and use $g^0=1$. These are independent choices because $w_1$ and $w_4$ are free. In all remaining cases where the second summand is present, both exponents are positive, and every residue modulo two equals each of its positive powers. Hence an additional factor of two divides every value exactly in the stated exceptional family.

To bound this improvement, specialize $w_1=1,w_4=t$, all other weights zero. The constant coefficient of $D$ is zero. Its linear coefficient counts a single mixed four-cycle. Modulo $2^{c+1}$ its only contribution comes from $(2,2)$ by (2), since a single mixed four-cycle has fewer than eight points. This contribution is $6\binom n2\binom k2$, of valuation exactly $c$. All coefficients have valuation at least $c$ by Kallat's coefficient-content theorem. Setting $t=2$ gives valuation exactly $c+1$, as every term of degree at least two is divisible by $2^{c+2}$.

## Primes dividing exactly one index

By symmetry suppose $p\mid n$ and $p\nmid k$, with $a=v_p(n)$. Use only $w_1=w_{p+1}=1$. All $C_m\equiv1\pmod p$: the shift factor is 1 and the initial indices $0\le m<p$ allow only fixed points. In (1) a second bound for each summand is
$$
 a-v(i)+\max(v(i!),v(j!)), \tag{5}
$$
because $\binom kj$ is an integer. If $i>p$ this is at least $a+v((i-1)!)\ge a+1$. For $i\le p, j\ge2p$ it is also at least $a+1$. We can therefore assume $i\le p, j<2p$.

Every allowed mixed cycle has length $p+1$. If there are $r$ such cycles then $r(p+1)=i+j\le3p-1$, so $r\le2$. For $p=2$, two cycles are impossible. For odd $p$ with $r=2$, order the cycles and choose their label sets first. For each choice there are $(p!)^2$ ways to cyclically order them. Forgetting the order of the two cycles divides by 2, a unit at $p$, so $v(Q_{i,j}(w))\ge2$. As $v\binom ni\ge a-1$, these terms vanish modulo $p^{a+1}$. For $r=1$ the mixed count is $p!$, of valuation one, and only $i=p$ can offset this factor. Then $j=1$ and the contribution is
$$
 p!\binom np k\, C_{n-p}C_{k-1}.
$$
It has valuation exactly $a$, hence $v_p(M)=a=v_p(T)$.

## Primes dividing neither index

If $p=2$, both indices are odd. Put $w_2=1$ and all other weights zero. The odd-indexed counts vanish. The count on $n+k$ points is the product of the odd numbers up to $n+k-1$, since it counts perfect matchings. The defect is odd.

For odd $p$ put $w_1=1,w_2=t$, all other weights zero, and write $I_m(t)=C_m(w)$. The product shift gives $I_{m+p}\equiv I_m\pmod p$ as polynomials, since $C_p\equiv1$. For $r=n\bmod p,\ s=k\bmod p$, both positive, reduce the defect to
$$
 I_{r+s}(t)-I_r(t)I_s(t).
$$
Its degree is at most $\lfloor(r+s)/2\rfloor<p$. Its coefficient of $t$ is $\binom{r+s}2-\binom r2-\binom s2=rs\ne0\pmod p$. A nonzero polynomial of degree below $p$ cannot vanish on all of $\mathbb F_p$, giving a weight assignment with valuation zero. Together the three prime cases prove the theorem.

## Verification and sources

Lean verifies the factorial divisibility of the mixed-cycle recurrence for every integer weight assignment, the full $nk$ factor at regular mixed supports, the two explicit polynomials $Q_{2,2}$ and $Q_{4,4}$, and their normalized parity identity. The complete fixed-divisor classification, including the reduction from the original permutation sum and the remaining prime cases, is proved in the written argument above. Run `lake build FrontierMath.OeisA398564`. [Lean certificate](Proof.lean)

The companion script uses the independent permutation recurrence $C_{m+1}=\sum_{r=0}^m (m)_r w_{r+1} C_{m-r}$. The gcd of its 238 integer specializations equals the predicted modulus for each of the 2,500 pairs $1\le n\le k,\ n+k\le100$. It also exhausts all binary weight assignments at $(4,8)$ and $(8,8)$; since $D/T$ has integer coefficients, these checks establish the extra factor at those two pairs independently of (4). Run `python problems/kallat-integer-modulus/check.py`. [Verification script](check.py)

The source paper explicitly poses the integer-weight problem, proves the coefficient-content result and records the five exceptional pairs up to total size 20. Searches for the exact statement, the author's follow-up work, OEIS A398564, integer fixed divisors of the cycle-index defect, and the displayed family located no earlier general classification. [Original paper, Remark 36 and Theorem 34](https://arxiv.org/abs/2610.15849) · [Author's formalization](https://github.com/ahaankallat/congruence-phenomena-lean) · [Higher-order formalization](https://github.com/ahaankallat/congruence-phenomena-higher-order-lean) · [OEIS entry](https://oeis.org/A398564)
