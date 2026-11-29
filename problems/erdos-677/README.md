# Erdős problem #677: a stronger gap bound

**Proposition.** There is an absolute $k_0$ such that for $k\ge k_0$, $n\ge0$, and $m\ge n+k$, equality of
$$
\operatorname{lcm}(n+1,\ldots,n+k)
=\operatorname{lcm}(m+1,\ldots,m+k)
$$
implies $m-n>k^{13/8}$. The original problem asks whether such a pair can exist at any gap. [Erdős problem #677](https://www.erdosproblems.com/677).

Danesh and Bianchetti prove $m+1\ll (m-n)^2/k$ in Theorem 17 and $m-n\gg_\eta k^{3/2-\eta}$ for every fixed $\eta>0$ in Theorem 23 of *Prime-Power Transport and a Three-Site Reduction*, IJMTT 72(9), 1–33 (2026). The proposition strengthens the latter bound by counting primes that divide a term in both the difference interval and the later block. The proof combines a two-multiplier count for large primes with the Brun–Titchmarsh inequality for intermediate primes. The comparison is with that paper's stated theorem. A limited literature search leaves priority undetermined. The proof below has not been formalized in Lean. [Danesh and Bianchetti, Theorems 17 and 23](https://ijmttjournal.org/archive/IJMTT-V72I9P101).

## LCM bounds

Let $d=m-n$, let $L$ be the common LCM, and put $r=2k-1$ and $R=d+k-1$. For every prime $p\mid L$, the maximal power $q=p^{v_p(L)}$ divides some $n+i$ and some $m+j$, with $1\le i,j\le k$. Therefore $q\mid d+j-i$, a positive integer in $[d-k+1,R]$. This gives
$$
 L\mid\operatorname{lcm}(d-k+1,\ldots,R). \tag{1}
$$

For any interval of $h$ positive integers, with product $Q$ and LCM $M$, write $\lambda_h=\operatorname{lcm}(1,\ldots,h)$. Then
$$
\frac{h!}{\lambda_h}\ \bigg|\ \frac QM\ \bigg|\ (h-1)!. \tag{2}
$$
For the first divisibility, each power $p^a\le h$ divides at least $\lfloor h/p^a\rfloor$ of the terms. In $v_p(Q/M)$, the contribution at level $a$ is the number of multiples of $p^a$ minus one if there is any multiple. The sum over $p^a\le h$ is at least $\sum_{p^a\le h}(\lfloor h/p^a\rfloor-1)=v_p(h!/\lambda_h)$, and the remaining levels are nonnegative. For the second divisibility, select a term with maximal $p$-adic valuation, at position $i$. For any other position $j$, the power of $p$ dividing its term also divides the selected term and hence their difference $j-i$. The sum of the resulting bounds is $v_p((i-1)!(h-i)!)\le v_p((h-1)!)$.

The upper bound on $Q/M$ for the later block and the lower bound for the $r$-term difference interval give
$$
 (m+1)^k \le (k-1)!\,L
 \le (k-1)!\,\frac{\lambda_r(2d)^r}{r!}. \tag{3}
$$
Here $R<2d$ and $r!/(k-1)!\ge k^k$. Writing $\psi(y)=\sum_{p^a\le y}\log p$ for Chebyshev's function, the prime number theorem gives $\log\lambda_r=\psi(r)=O(r)$. Taking $k$-th roots yields
$$
 m+1\le A\,d^2/k \tag{4}
$$
for an absolute $A$. The only estimate on $\psi$ used in this proof is a linear upper bound. In particular, the prime number theorem gives $\psi(y)\le 2y$ for all sufficiently large $y$.

## Lower bound on the later start

The later block contains no prime. A prime in it would exceed every earlier term, so it could not divide their LCM. Let $x=m+k$. By Theorem 1 of Baker, Harman and Pintz, $[x-x^{21/40},x]$ contains a prime for all sufficiently large $x$. If $k>x^{21/40}$, that interval lies in $(m,m+k]$, which would contradict the absence of a prime. Thus $k\le x^{21/40}$ for a collision at sufficiently large $k$. Because $m\ge k$, we have $x\le 2m$ and hence $m\ge \tfrac12 k^{40/21}$. From (3) we obtain
$$
 \log L\ge k\log\!\left(\frac{m+1}{k}\right)
 \ge \frac{19}{21}k\log k-k\log 2. \tag{5}
$$
[Baker, Harman and Pintz, *The Difference Between Consecutive Primes, II*, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf).

## Three ranges for prime factors

Assume for contradiction that there are collisions with arbitrarily large $k$ and $d\le k^{13/8}$. In the rest of the proof, error terms tend to zero uniformly along such collisions. Put
$$
 \beta=\frac{\log m}{\log k},\qquad
 P=\max\{k,\sqrt m\}\,(\log k)^2,\qquad
 u=\max\{0,\beta/2-1\}.
$$
Equations (4) and (5) imply
$$
 40/21-o(1)\le\beta\le9/4+o(1),\qquad
 \log L\ge (\beta-1)k\log k. \tag{6}
$$
In particular $0\le u\le 1/8+o(1)$, $\log(P/k)=(u+o(1))\log k$, and $d/m\ll k^{13/8-40/21}=o(1)$. Moreover (4) gives $d\gg k^{61/42}$ and hence $d\ge 2k$ and $d/P\to\infty$.

**Small primes and higher powers.** The base-level contribution from $p\le k$ to $\log L$ is at most $\psi(k)=O(k)$. All prime powers of $L$ are at most $R=d+k-1$, by (1). All contributions above the first power together total at most
$$
 \sum_{a\ge2,\;p^a\le R}\log p
 \ll \sqrt R\,(\log R)^2=o(k).
$$

**Intermediate primes.** Each $k<p\le P$ dividing $L$ has a positive integer multiplier $t$ with $d-k<tp\le d+k$. Thus
$$
 (d-k)/P<t\le(d+k)/k,\qquad
 (d-k)/t<p\le(d+k)/t.
$$
Write $A_0=(d-k)/P$, $B_0=(d+k)/k$ and $H_t=2k/t$. Since $d\le k^{13/8}$, uniformly in this range $H_t\gg k^{3/8}$. The Montgomery–Vaughan Brun–Titchmarsh inequality $\pi(x+H)-\pi(x)\le2H/\log H$ applies for $x>0$, $H>1$. For this $t$ it counts at most $4k/(t\log H_t)$ primes, each contributing at most $\log((d+k)/t)$. Thus the intermediate contribution is bounded by
$$
 4k\sum_{A_0<t\le B_0}\frac1t
   \left(1+\frac{\log((d+k)/(2k))}{\log(2k/t)}\right). \tag{7}
$$
This sum allows repetitions. [Montgomery and Vaughan, *The Large Sieve*, equation (1.12)](https://doi.org/10.1112/S0025579300004708), [Harman, explicit one-dimensional statement](https://repository.royalholloway.ac.uk/file/79ecc035-e26b-2eeb-aad0-589ab7793cf4/11/sumofdigitsrev.pdf).

The summands $1/t$ and $1/(t\log(2k/t))$ are positive and decreasing on $[A_0,B_0]$ for large $k$, since $\log(2k/B_0)>1$. For either function $f$ its sum is at most its integral from $A_0$ to $B_0$ plus $f(A_0)$. We have $A_0\to\infty$, and $\log(B_0/A_0)=\log(P/k)+\log((d+k)/(d-k))=(u+o(1))\log k$. Hence
$$
 \begin{aligned}
 \sum_{A_0<t\le B_0} \frac1t &\le (u+o(1))\log k,\\
 \sum_{A_0<t\le B_0} \frac1{t\log(2k/t)}
 &\le \log\frac{\log(2k/A_0)}{\log(2k/B_0)}+o(1)
 \le \log(1+8u/3)+o(1).
 \end{aligned}
$$
The last inequality follows from $\log(2k/B_0)\ge(3/8-o(1))\log k$ and $\log(2k/A_0)-\log(2k/B_0)=\log(B_0/A_0)$. Since $\log((d+k)/(2k))\le(5/8+o(1))\log k$, (7) bounds the intermediate contribution by
$$
 \left(4u+\tfrac52\log(1+8u/3)+o(1)\right)k\log k. \tag{8}
$$

**Large primes.** For every $p>P$ dividing $L$, there exist positive integers $t,s$ with
$$
 d-k<tp\le d+k,\qquad m<sp\le m+k.
$$
We may take $t\le T=\lfloor R/P\rfloor$. These inequalities give
$$
 \frac{mt}{d+k}<s<\frac{(m+k)t}{d-k}.
$$
The length between the two endpoints is $k(2m+d+k)t/(d^2-k^2)\le 6mkt/d^2$, using $m\ge d\ge2k$. For each candidate integer $s$, the interval $(m/s,(m+k)/s]$ contains at most $1+2kd/(mt)$ integers. Thus the number of distinct large primes is at most
$$
 \sum_{t=1}^T\left(1+\frac{6mkt}{d^2}\right)
              \left(1+\frac{2kd}{mt}\right)
 \le T+\frac{24mk}{P^2}+\frac{2kd}{m}(1+\log T)+\frac{24k^2}{P}. \tag{9}
$$
Here $T\le2d/P$, $\sum_{t\le T}t\le T^2$, and $T\ge1$ for large $k$. Each term on the right is $o(k)$. In detail, $T\ll k^{5/8}$, $mk/P^2\le k/(\log k)^4$, $(d/m)(1+\log T)=o(1)$, and $k^2/P\le k/(\log k)^2$. Each prime contributes $\log p\le\log R=O(\log k)$, so these primes together contribute $o(k\log k)$.

Adding all contributions gives
$$
 \frac{\log L}{k\log k}\le 4u+\tfrac52\log(1+8u/3)+o(1).
$$
If $\beta\le2$, then $u=0$ whereas (6) gives a lower bound of $19/21-o(1)$. If $\beta\ge2$, the lower bound from (6) is $\beta-1=1+2u$. For $u\le1/8+o(1)$ its excess over the upper bound is at least
$$
 1-2u-\tfrac52\log(1+8u/3)-o(1)
 \ge \tfrac34-\tfrac52\log(4/3)-o(1)\ge\tfrac1{48}-o(1).
$$
The last bound uses $\log(4/3)=\int_1^{4/3}dx/x\le 7/24$, obtained by integrating the chord above the convex function $1/x$. Both cases give a contradiction for sufficiently large $k$. This proves the proposition.

## A quantitative bound on the common divisor

**Theorem.** Let $M(x,k)=\operatorname{lcm}(x+1,\ldots,x+k)$. For every sufficiently large $k$, if
$$
 0\le n,\qquad k\le d=m-n\le k^{13/8},\qquad m\ge k^{7/4},
$$
then
$$
 \frac{M(m,k)}{\gcd(M(n,k),M(m,k))}\ \ge\ k^{k/1000}. \tag{10}
$$
This statement concerns every pair in the indicated range. It gives a lower bound on the factor of the later LCM lost on taking the gcd. Together with the prime-gap estimate for a hypothetical collision, (10) also gives the proposition at the start of the note.

**Proof.** Write $G=\gcd(M(n,k),M(m,k))$. Every prime power dividing $G$ occurs in both original intervals. Consequently $G$ divides the LCM of the $r=2k-1$ positive differences, as in (1). Using (2) on this interval gives $G\le \lambda_r(2d)^r/r!$. Since $r!\ge(r/e)^r$, $\log\lambda_r=O(r)$, and $k\le d$, this implies
$$
 \log G\le 2k\log(d/k)+O(k).
$$
Indeed $2d/r=(d/k)(2k/r)$, $\log(2k/r)=O(1/k)$, and $r\le 2k$. Independently (2) on the later interval gives $\log M(m,k)\ge (\beta-1)k\log k$ with $\beta=\log m/\log k$.

If $d\le k^{4/3}$, these estimates yield $\log(M(m,k)/G)\ge (3/4-2/3)k\log k-O(k)$. If $\beta\ge 9/4+1/500$, the bound $d\le k^{13/8}$ gives $\log G\le(5/4)k\log k+O(k)$, so the saving is at least $(1/500)k\log k-O(k)$. Both cases imply (10) for large $k$.

It remains to treat $k^{4/3}<d\le k^{13/8}$ and $7/4\le\beta<9/4+1/500$. Use the same $P$ and $u$ as before. We have $d/P\to\infty$ since $P\le k^{9/8+1/1000}(\log k)^2$, and $d/m\le k^{-1/8}$. These are the only separation and relative-size hypotheses used to bound (7)–(9), apart from $d\le k^{13/8}$ and the displayed choice of $P$. In particular, every prime divisor of $G$ has the two multipliers required for (9). Repeating the three prime ranges therefore gives
$$
 \frac{\log G}{k\log k}\le 4u+\tfrac52\log(1+8u/3)+o(1).
$$
When $\beta\le2$ this is $o(1)$ against a lower bound $\beta-1\ge3/4$ for $\log M(m,k)/(k\log k)$. Otherwise $\beta=2+2u$ and $u\le1/8+1/1000$. Define $F(u)=1-2u-(5/2)\log(1+8u/3)$. We proved $F(1/8)\ge1/48$ above. For $u\ge0$, $-(2+20/3)\le F'(u)<0$, giving
$$
 F(u)\ge \frac1{48}-\frac{2+20/3}{1000}>\frac1{1000}.
$$
The difference of the two logarithms is consequently at least $(1/1000)k\log k$ for sufficiently large $k$, uniformly in this last range as well. Exponentiating proves (10). The proof of (10) uses Brun–Titchmarsh and $\psi(x)=O(x)$; it does not require a theorem on primes in intervals of length $x^{21/40}$.

## Checking the result

From the repository root, run `lake build FrontierMath.LcmWindow`. [Lean source](Proof.lean)
