# Every positive value occurs at a primorial ratio in OEIS A251758

Robert G. Wilson v conjectured that each positive integer $k$ occurs as $a(x)$ for some quotient of primorials starting at the first prime $p\ge k$. Here “suitable large” means that an endpoint may be chosen for each $k$. More precisely, if $j=\#\{p_i<k\}$ and $P_i=\prod_{\ell=1}^i p_\ell$, then **for every $k\ge1$ there is an $i>j$ with $a(P_i/P_j)=k$**. This concerns existence at a primorial ratio. The separate question of the first occurrence of 8 was previously answered by Pablo Santana Torres, whose proof addresses the minimum. [OEIS A251758](https://oeis.org/A251758) · [Santana Torres's formalization](https://github.com/pablodrake/oeis-a251758)

## Successive primorial ratios

For a finite strictly increasing list $D=(d_0,\ldots,d_s)$ of positive integers, put
$$
R(D)=\sum_{h=0}^{s-1}\frac{1}{d_hd_{h+1}}.
$$
Write $R(x)$ for this sum on the sorted divisors of an integer $x\ge2$. Complementing a divisor by $d\mapsto x/d$ reverses the divisor list, so the defining quotient in A251758 gives $a(x)=\lfloor1/R(x)\rfloor$. Inserting a new $y$ between consecutive $u<v$ adds
$$
\frac{1}{uy}+\frac{1}{yv}-\frac{1}{uv}
=\frac{u+v-y}{uyv}>0.
$$
The gain is at most $1/(uy)$, because $u<y$. Appending $y$ after the last $u$ likewise adds $1/(uy)$.

Fix the initial prime $p$. Let $X$ be the product of a nonempty consecutive list of primes beginning at $p$, and let $q$ be the prime immediately following that list. The new divisors of $qX$ are exactly $qd$ for $d\mid X$. Every such divisor is above $p$, so its predecessor during insertion is at least $p$. Therefore
$$
0<R(qX)-R(X)
\le \frac{1}{pq}\sum_{d\mid X}\frac1d
=\frac1{pq}\prod_{r\mid X}\left(1+\frac1r\right)
\le \frac1{p^2}.
$$
Here the product is over prime $r\mid X$, and the last inequality follows by $1+1/r\le r'/r$ for the next prime $r'$. The ratios $r'/r$ telescope to $q/p$.

If $k$ itself is prime, the one-factor product $X=k$ works. If $k<p$, the initial value $R(p)=1/p$ is at most $1/(k+1)$. The desired interval for $R$ is $(1/(k+1),1/k]$, of width $1/(k(k+1))>1/p^2$. Thus the first prefix for which $R>1/(k+1)$, if one exists, has $a(X)=k$.

## A prefix crosses the lower endpoint

For $k=1$, the product $2\cdot3=6$ has $R=13/18$. For $k>1$ with $k<p$, let $r$ be the prime preceding $p$. Then $r<k<p$, so $1/(k+1)\le 1/(r+2)$. Any prefix of primes beginning at $p$ has among its divisors $1$ and those primes. The insertion inequality shows that the sum over just these divisors is a lower bound for $R$.

**Finite range.** For $k<396738$, the script checks all consecutive pairs $r<p$ with $r<396738$. Summing on the list consisting of $1$ and the primes in $[p,2p]$ suffices to exceed $1/(r+2)$ except at three pairs. The same test passes at $(r,p)=(7,11),(23,29),(113,127)$ on using the endpoint $37,79,281$, respectively. Each term of the sum is rounded down to an integer multiple of $10^{-18}$, so the strict comparison of integers certifies the strict comparison of the exact sums. [Exact finite check](../../tools/check_a251758_ratios.py)

**Remaining range.** Let $k\ge396738$, set $z=k+1$, and suppose $k<p$. Proposition 6.8 of Dusart gives a prime strictly above $z$ and at most $z(1+1/(25\log^2 z))$. Since $z\le p$ and $p$ is the least prime at least $k$, this yields
$$
p\le z\left(1+\frac1{25\log^2 z}\right)\le 2z,\qquad
\frac1z-\frac1p\le\frac1{25p\log^2 z}.
$$
The inequalities include the case $p=z$. [Dusart, Proposition 6.8](https://arxiv.org/abs/1002.0442)

Theorem 6.9, equation (6.5), of the same paper gives $\pi(2p)\ge 2p/\log(2p)$ and $\pi(p)\le (p/\log p)(1+1.2762/\log p)$. Here $\log p>6$, so the parenthesis is less than $5/4$, and $p\ge256$ gives $\log(2p)\le (9/8)\log p$. Consequently
$$
\pi(2p)-\pi(p)>
\left(\frac{16}{9}-\frac54\right)\frac p{\log p}>
\frac{p}{2\log p}.
$$
Taking all primes through $2p$ gives one new adjacent-prime summand for each prime in $(p,2p]$, with each summand at least $1/(4p^2)$. Their total is greater than $1/(8p\log p)$. Since $p\le2z$, we have $\log p\le2\log z$, and $\log z>6$ implies
$$
\frac1{8p\log p}\ \ge\ \frac1{16p\log z}\ >\ \frac1{25p\log^2 z}.
$$
Thus this prefix has $R>1/z$, as required. [Dusart, Theorem 6.9](https://arxiv.org/abs/1002.0442)

The crossing and the bound on each increase give a prefix with value $k$ in every case. The finite check and the cited explicit prime estimates are used in the written proof.

Lean verifies the [single-insertion inequality](../../FrontierMath/OeisA251758Insertion.lean) and the [Euler-product and crossing inequalities](../../FrontierMath/OeisA251758Steps.lean). Lean also checks the step bound on the actual ordered divisors when a larger prime is appended. The finite search and the prime estimates enter the written theorem. [Prime-product step](../../FrontierMath/OeisA251758PrefixStep.lean)

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA251758PrefixStep`. [Lean source](Proof.lean)

[A251758 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A251/A251758.seq)
