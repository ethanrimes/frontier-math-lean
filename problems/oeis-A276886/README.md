# A Beatty sequence contains every starred binomial-maximum index

M. F. Hasler asked in A094350 whether A276886 contains the indices of its nonsquare maxima and the additional Fibonacci tie indices A081009. **Every one of these indices belongs to A276886.** Their union has natural density $2/5$. The additional integers in A276886 have density $1/\sqrt5-2/5$, approximately 4.72% of all positive integers. [Hasler's observation](https://oeis.org/A094350) · [A276886](https://oeis.org/A276886) · [Starred-index classification](../oeis-A094291/)

## Proof of inclusion

Put $R=2+\varphi=(5+\sqrt5)/2$. By definition, a positive integer is in A276886 when it is absent from all consecutive sums of the first differences of the sequence $\lfloor Rk\rfloor$, beginning at $k=0$. Equivalently it is absent from all differences $\lfloor R(a+k)\rfloor-\lfloor Ra\rfloor$ for $a\ge0$ and $k\ge1$. [Kimberling's definition](https://oeis.org/A276886)

Fix a starred index $n$. Let $q=n+1$, and write $y=j+1$, where the pair $(j,j+1)$ realizes the binomial maximum. The neighboring entries give $2y\le q$ and

$$
(q-2y)^2\le y(q-y)\le(q-2y+1)^2.
$$

We will place the two successive multiples $R(y-1)$ and $Ry$ on opposite sides of the entire interval $(q-2,q)$. The relevant factorization is

$$
(s-2t)^2-t(s-t)=(s-Rt)(s-(5-R)t).
$$

For $s\ge2t$ and $t>0$, the second factor is positive. The lower peak inequality therefore gives $q\le Ry$. For the other side write $w=q-2y$. We claim $(y-1)(q-y-1)\le w^2$. If $q+2\le4y$, subtract $q-1$ from the upper peak inequality and use $2w+1\le q-1$. Otherwise $w\ge2(y-1)$, and the claim follows from $w^2-(y-1)(w+y-1)=(w-2(y-1))(w+y-1)+(y-1)^2$. Applying the factorization at $(s,t)=(q-2,y-1)$ proves $R(y-1)\le q-2$. For $y=1$ this last inequality is immediate.

Every positive integer $k$ now satisfies $Rk\le n-1$ or $Rk\ge n+1$. Adding $Ra$ and taking floors shows that the corresponding Beatty difference is at most $n-1$ or at least $n+1$. This is the required inclusion, for every possible starting index $a$.

## Density of the additional indices

Here the peak inequalities are used in both directions. The lower one is strict since equality implies $q^2=5(q-2y)^2$. Set $t=y-q/R$. The lower inequality implies $t>0$. The upper one is equivalent to

$$
(5t-2)(q-2y)+5t^2\le1.
$$

In particular $t<1/2$, so the only candidate is $y=\lceil q/R\rceil$. Conversely this candidate satisfies the admissibility condition $2y\le q$ for all sufficiently large $q$. Whenever $0<t\le2/5$, both peak inequalities then hold. For a peak with $t>2/5$, put $c=1-2/R=1/\sqrt5$. Since $q-2y=cq-2t>cq-1$, we have

$$
t \le \frac25+\frac{1}{5(cq-1)}
$$

for $cq>1$. The fractional parts of $q/R$ are equidistributed because $1/R$ is irrational. Thus $\lceil q/R\rceil-q/R$ is equidistributed in the unit interval as well. For every $\varepsilon>0$ the candidate interval for a peak eventually lies between $(0,2/5]$ and $(0,2/5+\varepsilon]$. Taking densities and letting $\varepsilon$ decrease to zero gives density $2/5$.

Dekking proved that the complement of A276886 in the positive integers consists of $\lfloor kR\rfloor$ and $\lfloor kR\rfloor+1$ for $k\ge1$. These two sets are disjoint and each has density $1/R$. Subtracting the density of the starred indices gives $1-2/R-2/5=1/\sqrt5-2/5$. In particular, A276886 has infinitely many additional terms. [Dekking's description](https://oeis.org/A276886) · [Dekking, *The Frobenius problem for homomorphic embeddings of languages into the integers*](https://doi.org/10.1016/j.tcs.2018.04.023)

## Verification and prior work

Lean proves the inclusion directly from the binomial maximum to exclusion of every Beatty difference. The final theorem combines it with the previously verified disjoint-union classification. The density calculation above uses the classical equidistribution theorem for irrational rotations. [Lean proof](Proof.lean) · [Binomial maximum](../oeis-A094291/)

```sh
lake build FrontierMath.OeisA276886
lake env leanchecker FrontierMath.OeisA276886
```

On November 29, 2026 we checked both OEIS source records and searched combinations of the sequence identifiers, Greenberg's maximum, the Beatty sums-complement and the proposed inclusion and density. Dekking gives the complementary Beatty sequences, and Greenberg gives the maximization criterion. We found no earlier public proof of the inclusion or density of the excess in the sources searched. [Dated observation](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A094/A094350.seq) · [Greenberg, Lemma 8](https://arxiv.org/abs/cs/0301030)
