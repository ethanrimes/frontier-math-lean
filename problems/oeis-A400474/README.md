# Exact angular point counts for OEIS A400474

For every $n\ge3$, the maximum number of interior points in a triangle whose three viewing angles are distinct integer multiples of $\pi/n$ is
$$a(n)=\frac{n^2-4n+c}{3},
\qquad
(c_0,c_1,c_2,c_3,c_4,c_5)=(6,-3,4,3,0,-5),\quad c=c_{n\bmod6}.$$
This proves the formula conjectured in the sequence entry. [OEIS A400474](https://oeis.org/A400474)

## The angles determine an interior point

Use radians initially. Write $A,B,C$ for the angles of a nondegenerate triangle $ABC$, and let $x=\angle BPC$, $y=\angle CPA$, and $z=\angle APB$. The exact range of these triples for interior $P$ is
$$x+y+z=2\pi,\qquad A<x<\pi,\qquad B<y<\pi,\qquad C<z<\pi.$$

To see the restriction on $z$, write $\theta=\angle BAP$ and $\eta=\angle ABP$. Both angles lie strictly between zero and their corresponding triangle angles. It follows that $z=\pi-\theta-\eta$ lies in $(C,\pi)$. Relabeling gives the other two restrictions. The three viewing angles sum to $2\pi$, since $P$ is interior.

Conversely, fix $z\in(C,\pi)$. For any
$$
\max(0,\pi-B-z)<\theta<\min(A,\pi-z),
$$
take the rays at $A$ and $B$ making angles $\theta$ and $\pi-z-\theta$ with $AB$ and $BA$, respectively, on the side of $C$. They meet at an interior point $P$ with $\angle APB=z$. The intersection varies continuously with $\theta$ by the sine law. As $\theta$ approaches its lower endpoint, $P$ approaches $B$ or the side $BC$. The limit of $x$ is $2\pi-z-B$ in the first case and $\pi$ in the second, giving $\min(\pi,2\pi-z-B)$. As $\theta$ approaches its upper endpoint, $P$ approaches $A$ or the side $AC$. The limit of $x$ is $A$ in the first case and $\pi-z$ in the second, giving $\max(A,\pi-z)$. When an endpoint corresponds to equality of the two alternatives, their formulas agree. The hypotheses on $x$ and $y=2\pi-x-z$ put $x$ strictly between the two limits, so it occurs at an interior point.

There is at most one such point. The loci for the fixed angles $z$ and $x$ on the relevant sides of $AB$ and $BC$ are arcs of two circles, both passing through $B$. If the circles coincide, they are the circumcircle of $ABC$, which contains no point strictly inside the triangle. Otherwise their only possible intersection other than $B$ is a single point.

## Integer counts and the maximum

Now measure angles in units of $\pi/n$. Subtract the three viewing angles from $n$ to obtain distinct positive integers $u,v,w$ summing to $n$. If the three triangle angles have floors $\alpha,\beta,\gamma$, the forbidden cases are
$$v+w\le\alpha,\qquad u+w\le\beta,\qquad u+v\le\gamma.$$
The sets are disjoint. For instance, the first two would imply $n+w\le\alpha+\beta<n$. Each floor is nonnegative and less than $n$, and $n-2\le\alpha+\beta+\gamma\le n$.

The number of ordered distinct positive triples with sum $n$ is
$$T_n=\binom{n-1}{2}-3\left\lfloor\frac{n-1}{2}\right\rfloor+2[3\mid n].$$
The three equal-coordinate sets each have cardinality $\lfloor(n-1)/2\rfloor$, and any intersection among them consists of the all-equal triple if $3$ divides $n$.

Let $L_n(a)$ count triples forbidden by $v+w\le a$. For $1\le s<n$, fix $v+w=s$ and put $u=n-s$. First there are $s-1-[2\mid s]$ ordered distinct positive pairs $(v,w)$. The pairs with $u=v$ or $u=w$ remove two more exactly when $2s>n$ and $3s\ne2n$. When $3s=2n$, that pair was already excluded by $v=w$. If $f(a)$ counts ordered distinct positive pairs with sum at most $a$, this yields
$$
L_n(a)=f(a)-2\max(0,a-\lfloor n/2\rfloor)+2[3\mid n,\ 2n/3\le a].
$$
Here $f(2j)=2j(j-1)$ and $f(2j+1)=2j^2$, so $f(a+1)-f(a)=2\lfloor a/2\rfloor$.

Set $q=\lfloor(n-2)/3\rfloor$, $r=(n-2)\bmod3$, and $g=2\lfloor q/2\rfloor$. For $n\ge6$ we have $q+2\le\lfloor n/2\rfloor$. The increments of $L_n$ below $q$ equal those of $f$ and are at most $g$. At and above $q$, they are at least $g$. In fact, they still equal those of $f$ as long as the next threshold is at most $\lfloor n/2\rfloor$. For a step from $a$ past this threshold we have $a\ge q+2$. The increment is at worst $2\lfloor a/2\rfloor-2\ge g$, because the subtraction in $L_n$ can increase by at most two and the indicator is nondecreasing.

Consequently $L_n(a)\ge L_n(q)+g(a-q)$ for every angle floor. The total loss is at least $3L_n(q)+gr$. Equality holds for the three floors $q,q,q$ with one added to exactly $r$ of them. These floors sum to $n-2$, so adding $2/3$ to each gives positive angles summing to $n$. Thus a triangle attains the bound. For $3\le n\le5$, there are no distinct positive triples because their smallest possible sum is six.

The answer for $n\ge6$ is therefore $T_n-3f(q)-gr$. Substitution for the six residues of $n$ modulo six gives the displayed formula. The same formula gives zero for $n=3,4,5$.

## Checking the arithmetic

Lean proves the exact upper bound over the admissible floor data and constructs balanced floor data attaining it. The principal theorem is `maximum_score`. The circle and ray argument, inclusion-exclusion for $T_n$, and the per-angle count are established above on paper. [Lean arithmetic](Proof.lean)

```sh
lake build FrontierMath.OeisA400474
lake env leanchecker --fresh FrontierMath.OeisA400474
```

## Prior-publication check

On November 29, 2026, searches for A400474, the problem's angular formulation, its value at 180, and the closed formula found the OEIS conjecture and computation. We found no earlier public proof of the formula for all $n$. The entry already supplied sketches of the geometric reduction and the disjoint exclusions. [OEIS source](https://github.com/oeis/oeisdata/blob/main/seq/A400/A400474.seq)
