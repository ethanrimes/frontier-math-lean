# When a binomial-product maximum is a square

Geoffrey Caveney asked whether every index in OEIS A094350 has a minimal Lucas representation ending in 1, in 1010, or in 1010 followed by copies of 0010. **This is an exact characterization.** A word belongs precisely when it ends in 1 or in $1010(0010)^k$ for some $k\ge0$. For example, 41 has word 10100010. This also explains the conjectured inclusion of A399306, whose words use the first two endings. [A094350](https://oeis.org/A094350) · [A399306](https://oeis.org/A399306) · [Minimal Lucas representations](https://oeis.org/A130310)

## A test using consecutive squares

The sequence selects those $n$ for which the maximum of
$$
B_n(j,k)=\binom{n-k}{j}\binom{n-j}{k},\qquad j,k\ge0,\quad j+k\le n
$$
is a nonsquare. This reindexes A094291 by putting $k=n-i$. Ronald Greenberg already determined the balanced maximizing pairs for this binomial product in 2003. We use that result as a starting point. The Lean proof also derives the comparison directly. [Definition of A094291](https://oeis.org/A094291) · [Greenberg, Lemmas 5–8](https://arxiv.org/abs/cs/0301030)

For fixed $j+k$ the maximum is attained with $|j-k|\le1$. Indeed, with $h=n-j-k$ each factor is of the form $b(i)=\binom{h+i}{i}$. The ratio $b(i+1)/b(i)=1+h/(i+1)$ decreases with $i$, so moving one unit from the larger index toward the smaller one cannot decrease the product.

The balanced scores alternate between diagonal squares $D_j=B_n(j,j)$ and $U_j=B_n(j,j+1)$. Their ratios in the interior are
$$
\frac{U_j}{D_j}=\frac{(n-2j)^2}{(n-j)(j+1)},\qquad
\frac{D_{j+1}}{U_j}=\frac{(n-2j-1)^2}{(n-j)(j+1)}.
$$
As $j$ increases, the numerators decrease and the common denominator increases on the admissible range. A strict off-diagonal peak is therefore global. Put $q=n+1$ and $y=j+1$. The strict peak condition is
$$
(q-2y)^2<y(q-y)<(q-2y+1)^2,\qquad 1\le y,\quad 2y\le q.
$$
When the next diagonal does not exist, $q=2y$ and the lower inequality follows from positivity. The middle integer lies strictly between consecutive squares. Since $U_j=\binom{n-j-1}{j}^2(n-j)/(j+1)$, a square $U_j$ would make $y(q-y)$ the square of a rational number, hence an integer square. Conversely a nonsquare maximum must be off the diagonal and strictly greater than every adjacent diagonal. This proves the test in both directions. [Lean proof of the comparison](../../FrontierMath/OeisA399306Max.lean)

## A short interval

Write $s=\sqrt5$, $\lambda=(5-s)/10$ and $u=y-\lambda q$. The preceding test is equivalent to the existence of an integer $y$ with $0<u\le 2/5$. Two identities explain the upper endpoint:
$$
y(q-y)-(q-2y)^2=u(sq-5u),
$$

$$
5\big((q-2y+1)^2-y(q-y)\big)-1=(5u-2)(5u-2-sq).
$$
If $0<u\le2/5$ and $q\ge2$, then $0<y\le q/2$, the first right-hand side is positive, and the second is nonnegative. Conversely, the upper strict square inequality has an **integer** difference of at least one. Its displayed factorization forces $5u<2$, since the second factor is negative for $y\le q/2$. The first identity forces $u>0$. The case $q=1$ has no integer in the interval. [Lean interval lemma](../../FrontierMath/OeisA399306Interval.lean)

## Reading the last digits

Put $t=(\sqrt5-1)/2$. Number the Lucas digits $d_i$ from the right, where the weights are $L_0=2,L_1=1,L_2=3,\ldots$. In the minimal representation consecutive digits cannot both be one, and digits 0 and 2 cannot both be one. Write $E=\sum_i d_i(-t)^i$. The recurrence for Lucas and Fibonacci numbers gives
$$
\lambda L_i=F_{i-1}-(-t)^i/\sqrt5,\qquad F_{-1}=1.
$$
Thus $f=\sum d_iF_{i-1}$ is an integer and $f-\lambda q=(E-t)/\sqrt5$.

When $d_0=1$, the next two digits vanish. Bounding the remaining contributions by the positive and negative geometric tails shows $f$ is in the required interval. When $d_0=0$, one has $-1<E<t$. Only $f+1$ can enter the interval. The upper bound on its displacement is equivalent to $5E+3+t\le0$.

Inspect the digits from the **units end**. If the first bit is 1 or the first two bits are 00, the expression $5E+3+t$ is positive. This also holds for the truncated words 01 and 010. A prefix 0101 forces the next digit to vanish if present. The geometric tail then gives $E<-t-t^3+t^5$ and $5E+3+t<0$. Finally, if the word starts with 0100, removing those four digits changes $E$ to $E'$ with $E=-t+t^4E'$. Consequently
$$
5E+3+t=t^4(5E'+3+t).
$$
The sign survives each such removal. These possibilities exhaust words without adjacent ones and exclude equality with zero. In the usual reading direction the negative sign therefore means the word ends in $1010(0010)^k$. Together with the case $d_0=1$ this proves the characterization. [Lean suffix comparison](../../FrontierMath/OeisA094350Suffix.lean)

## Sources and verification

On November 29, 2026, searches by both sequence IDs and by the Lucas and binomial descriptions found Greenberg's earlier maximum formula and work on Lucas numeration. We found no earlier public proof of this suffix characterization. The 2003 binomial result is acknowledged above. [Source question](https://oeis.org/A094350) · [Brown on Lucas representations](https://www.fq.math.ca/Scanned/7-3/brown.pdf)

The theorem `nonsquare_maximum_iff_greedy_suffix` quantifies over all natural-number indices and computes the greedy expansion of each index. From the repository root, run `lake build FrontierMath.OeisA399306`. [Lean source](Proof.lean)

[A094350 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A094/A094350.seq) · [A094291 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A094/A094291.seq)
