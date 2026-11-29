# Description trees for A336110 and A401900

The description-tree refinement conjectured in A401900 and in Voloshyn's
Section 3.7 holds for every size. If $T(s,j)$ is entry $j$ of signed row
$s$ of A336110, then
$$
(-1)^{j-1}T(s,j)
=\#\{\tau:\tau\text{ is a type }(2,2)\text{ description tree with }s
\text{ edges and }\nu(\tau)=j+1\},
\qquad s\ge1,\quad 1\le j\le s.
$$
Here $\nu$ counts leaves and internal vertices whose label is maximal.
In particular the absolute row polynomial of A336110 equals the tree
enumerator stipulated by A401900. [A401900](https://oeis.org/A401900) ·
[A336110 source and algebraic generating function](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A336/A336110.seq) ·
[Voloshyn, §§3.2 and 3.7](https://arxiv.org/html/2611.11670v1)

## The generating equation for labeled plane trees

Work over $K=\mathbb Q(z)$ with formal size variable $q$ and a variable
$x$ marking the root label. Temporarily let the root have the same allowed
labels as any other vertex. Let $F(x)\in K[x][[q]]$ count these nonempty
rooted plane trees, with $q$ per vertex, $z$ per leaf or maximal internal
vertex, and $x^\ell$ when the root label is $\ell$. Let
$V(x)=1/(1-F(x))$ count ordered forests of such trees, so $x$ now marks
the sum of their root labels, and write $v=V(1)$.

The weights define formal series with polynomial coefficients. Every tree
of $r$ vertices has root label at most $2r$, by induction from the
inequality at each vertex, and there are finitely many plane trees and
labelings of any fixed size. The forest series is a valid geometric series
because $F(x)$ has constant term zero in $q$.

Attach a new root to an ordered forest whose root labels sum to $c$.
The possible new labels are $2,\ldots,2+c$. The nonmaximal labels
contribute $x^2(1+x+\cdots+x^{c-1})$, and the maximal label contributes
$z x^{2+c}$. The same formula works at $c=0$, when the root is a leaf
and contributes $z x^2$. Consequently
$$
F(x)=qx^2\left(zV(x)+\frac{v-V(x)}{1-x}\right).
$$
The difference quotient is a polynomial in $x$ in each coefficient of
$q$. Multiplying the equation by $V(x)(1-x)$ and using
$F(x)V(x)=V(x)-1$ gives $Q(x,V(x))=0$, where
$$
Q(x,y)=A(x)y^2+B(x)y+C(x),\quad
\begin{cases}
A(x)=q x^2(z(1-x)-1),\\
B(x)=q x^2v-(1-x),\\
C(x)=1-x.
\end{cases}
$$

Now impose the actual description-tree rule that the root is maximal.
At $x=1$ the root contributes $qz$ and its children still form any
ordered forest. The size-one leaf accounts for $qz$, so the series for
these trees with at least one edge is $qz(v-1)$. Passing from vertices
to edges and from $\nu$ to $\nu-2$ divides by $qz^2$. The maximal root
and at least one leaf ensure $\nu\ge2$. Therefore the
tree polynomial series is
$$
\sum_{s\ge1}q^s\sum_{\substack{\tau\\s\ {\rm edges}}}z^{\nu(\tau)-2}
=\frac{v-1}{z}.
$$

## The double root in the label variable

Write $G(x)=Q_y(x,V(x))=2A(x)V(x)+B(x)$. Since $G(x)=x-1+O(q)$,
there is a unique series $X=1+\sum_{r\ge1}X_rq^r$ in $K[[q]]$ with
$G(X)=0$. Indeed, once the terms below degree $r$ have been chosen,
the coefficient of $q^r$ in $G(X)$ is $X_r$ plus a known expression
in the earlier terms, because every term besides $X-1$ is multiplied
by $q$. This chooses $X_r$ without any division. Substitution at
$X$, despite the constant term 1, is well defined because every
coefficient in $K[x][[q]]$ is a polynomial in $x$.

The discriminant $D(x)=B(x)^2-4A(x)C(x)$ satisfies the identity
$$
D(x)=G(x)^2-4A(x)Q(x,V(x))=G(x)^2.
$$
Differentiating with respect to $x$ coefficient by coefficient gives
$D'(x)=2G(x)G'(x)$. Evaluating at $X$ gives $D(X)=D'(X)=0$.
Thus the discriminant of the quartic $D$ in $x$ vanishes. This also
follows directly from its polynomial formula and the two equations at
$X$, without any assumption about distinct roots or specializing only
at values where the quartic has simple branches.

## Comparison with the exact OEIS series

With $v$ regarded as an indeterminate, the five quartic coefficients of
$D(x)$, from degree four down to zero, are
$$
q^2v^2-4qz,\quad
2qv+4q(2z-1),\quad
1-2qv-4q(z-1),\quad -2,\quad 1.
$$
Substituting these into the quartic discriminant gives
$$
\operatorname{disc}_x(D)=256 q^3 N(q,z,v), \qquad N(0,z,v)=z(1-v).
$$
Independently, write $P_4(g;u,h)$ for the GWW quartic (Voloshyn (3.10)).
Direct substitution gives
$$
256 P_4\bigl(q(1-z)^2v-z/2;-z,h\bigr)
=16 q(1-z)^6N(q,z,v),\qquad h^2=4q(1-z)^3.
$$
Only $h^2$ occurs in $P_4$, so no choice of a square root of $q$ is
necessary. Both identities are checked as polynomial identities in Lean.
The code also checks that a double root forces the indicated quartic
discriminant to vanish. [Algebra certificate](Algebra.lean)

Let $P_s(u)=\sum_{j=1}^s T(s,j)u^j$ for $s\ge1$, and $P_0(u)=u$.
The explicit algebraic generating function in A336110 defines
$$
H(u,t)=\sum_{s\ge0}\frac{P_s(u)t^s}{(1+u)^{3s+1}},
\qquad g=u/2+t(1-H(u,t)),
$$
and states that $P_4(g;u,h)=0$ with $h^2=4t$.
Use $u=-z$ and $t=q(1-z)^3$, and put
$$
v_{\mathrm{OEIS}}=1-\sum_{s\ge1}P_s(-z)q^s.
$$
Then $1-H(-z,q(1-z)^3)=v_{\mathrm{OEIS}}/(1-z)$, so
$g=q(1-z)^2v_{\mathrm{OEIS}}-z/2$. The second polynomial identity
therefore gives $N(q,z,v_{\mathrm{OEIS}})=0$. The double-root argument
and the first polynomial identity give $N(q,z,v)=0$ for the tree series.

All cancellations occur in the integral domain $K[[q]]$. In particular
$q$ is nonzero, $1-z$ and $z$ are units in $K$, and none of the
arguments divide by a quantity after evaluating at $z=0$ or $z=1$.
After cancelling the displayed powers of $q$, uniqueness is elementary.
For any series $w$, the coefficient of $q^r$ in $N(q,z,w)$ is
$-z[q^r]w$ plus an expression in the coefficients of $w$ below
degree $r$, with the constant contribution $z$ if $r=0$. Hence the
normalized equation determines its branch over $K$ recursively,
including the constant term $w(0)=1$. This resolves the singularity
of the original quartic at $q=0$ without invoking uniqueness there.
Thus $v=v_{\mathrm{OEIS}}$.

Comparing coefficients of $(v-1)/z$ now gives
$$
\sum_{\substack{\tau\\s\ {\rm edges}}}z^{\nu(\tau)-2}
=-P_s(-z)/z
=\sum_{j=1}^s(-1)^{j-1}T(s,j)\,z^{j-1}.
$$
Each coefficient on both sides is a polynomial in $z$, so equality over
$K$ proves the polynomial identity, including at $z=0,1$. This also
establishes the alternating signs needed to convert from signed rows to
the absolute values specified in A401900.

## The A401900 coefficients count pairs

Let $B_s(z)$ be the absolute row polynomial of A336110, $D_s(z)$ the
row polynomial of A401900, and $E_s(z)$ the row polynomial of A140136.
The published polynomial identity is
$$
(1+z)^{3s+1}B_s(z)=D_s(z^2)+4^s z E_s(z^2).
$$
The odd summand on the right contributes nothing to $[z^{2k}]$.
By the tree formula proved above, the contribution of a fixed tree
$\tau$ to that coefficient on the left is the number of subsets of
a set of $3s+1$ distinguishable slots of size $2k-\nu(\tau)+2$.
Thus $[z^k]D_s(z)$ counts pairs $(\tau,M)$ with
$\nu(\tau)-2+|M|=2k$, as proposed in A401900. A local interpretation
of those slots and a direct bijection with the path formulation remain
open. [A401900 formulas](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A401/A401900.seq)

## Source check and verification

On November 29, 2026, exact accession, author, and alternate searches
for “description-tree refinement,” “Gross–Witten–Wadia” with “description
trees,” and the A336110 tree conjecture surfaced the OEIS entries and
Voloshyn's preprint. Searches also covered GitHub, trureturing, and Left
to Solve. The examined OEIS snapshot was commit `6b5fcbc`, including A401900 revision 14
(November 23, 2026) and A336110 revision 204 (November 13, 2026).
The only version of arXiv:2611.11670 listed was v1 (November 8, 2026), whose
Section 3.7 labels the identity conjectural and reports checks through nine
edges. Voloshyn's discussion of the Horn companion in arXiv:2609.31189v3
(November 20, 2026) also leaves the refinement open. The Left to Solve submission for A401900 proves
reflexivity of a hardcoded partial table, with formal target
`∀ n : ℕ, a n = a n`. We found no follow-up proof of the description-tree
refinement. The Cori–Schaeffer enumeration gives the known row totals.
[Preprint version history](https://arxiv.org/abs/2611.11670) ·
[Earlier discussion, §4.6](https://arxiv.org/html/2609.31189v3#S4.SS6) ·
[Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/c5ec6d13d4310203d58d8324d31468b19f3db6c6/statements/oeis-a401900.lean) ·
[Submission #88161](https://github.com/lefttosolve2/open-math-agents/pull/88161)

From the repository root, run
`lake build FrontierMath.OeisA401900Series`. Lean checks the polynomial
elimination identities and the formal branch comparison, including the
cancellation of powers of the series variable and uniqueness over the
formal power series ring. The generating-series derivation and the
existence of the double-root series are proved above in ordinary
mathematical form. [Algebra certificate](Algebra.lean) ·
[Formal branch comparison](Series.lean)
