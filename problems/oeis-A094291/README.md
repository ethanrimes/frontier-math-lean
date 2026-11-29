# Fibonacci indices for ties in a binomial maximum

M. F. Hasler observed on September 2, 2026 that an off-diagonal pair attains the maximum in A094291 at every nonsquare maximum and at certain additional indices beginning 1, 12, 88, 609 and 4180. He asked whether those additional indices are exactly A081009. They are. For each integer $n\ge1$, an off-diagonal balanced pair attains the maximum if and only if the maximum is nonsquare or $n+1=F_{4r+3}$ for some $r\ge0$. The two classes are disjoint. We use $F_0=0,F_1=1$. [Hasler's question](https://oeis.org/A094291) · [Additional indices in A094350](https://oeis.org/A094350) · [Definition of A081009](https://oeis.org/A081009)

## From a maximum to an equation

Write $S_n(a,b)=\binom{n-b}{a}\binom{n-a}{b}$ with $a+b\le n$. This is the original entry after substituting $a=j$, $b=n-i$. Put $D_j=S_n(j,j)$ and $U_j=S_n(j,j+1)$. At fixed $a+b$, a balanced pair maximizes the product. In the balanced list $D_0,U_0,D_1,U_1,\ldots$, the ratio of successive entries has a decreasing numerator and a nondecreasing denominator. Thus $U_j$ is a global maximum exactly when it is at least as large as both neighbors that exist. Greenberg gave the balancing argument and an explicit radical test for two maximizing lengths in 2003. [Greenberg, *Bounds on the Number of Longest Common Subsequences*, Lemmas 5–8](https://arxiv.org/abs/cs/0301030)

Set $q=n+1$ and $y=j+1$. The admissibility condition is $2y\le q$. The two comparisons give

$$
(q-2y)^2 \le y(q-y) \le (q-2y+1)^2.
$$

At the final admissible off-diagonal entry the left inequality holds automatically. Equality on the left is impossible. With $w=q-2y$ it would imply $q^2=5w^2$ for positive $q$, contradicting parity of the exponent of 5. Strictness on both sides characterizes a nonsquare maximum, as proved in the [binomial maximum lemmas](../../FrontierMath/OeisA399306Max.lean). Equality on the right says precisely that $U_j=D_j$. As $D_j$ is a square, this gives disjointness.

## Solving the equality

Set $x=q-y\ge y$. The right equality becomes $(x-y+1)^2=xy$. Any prime dividing both $x$ and $y$ would divide both $x-y$ and $x-y+1$. Thus $x,y$ are coprime and each is a square, say $x=u^2$ and $y=v^2$. Taking positive square roots gives

$$
u^2+1=uv+v^2,\qquad u\ge v\ge1.
$$

The only solution with $u=v$ is $(1,1)$. For $u>v$, the identity gives $v\ge2$ and $3v/2\le u<2v$. Indeed $u\ge2v$ would give $u(u-v)\ge2v^2$, and $2u<3v$ would give $4(u^2-uv-v^2)<-v^2\le-4$. The pair $(u-v,2v-u)$ therefore consists of positive integers in decreasing order, satisfies the same identity and has smaller first coordinate. Reversing this descent sends $(a,b)$ to $(2a+b,a+b)$. All solutions, in order, are $(F_{2r+2},F_{2r+1})$. The Fibonacci addition formula gives

$$
q=u^2+v^2=F_{4r+3}.
$$

Conversely, each such Fibonacci pair satisfies the identity and yields an admissible tie by taking $y=v^2$. This proves the equivalence for the original maximum.

## Verification and prior work

The Lean theorems `tie_iff_fibonacci`, `starred_iff` and `fibonacci_excludes_nonSquare` connect the globally maximizing pair to the Fibonacci condition and prove disjointness. The arithmetic descent has its own module. [Main theorems](Proof.lean) · [Arithmetic descent](../../FrontierMath/OeisA081009Tie.lean) · [Extremal comparisons](../../FrontierMath/OeisA399306Max.lean)

```sh
lake build FrontierMath.OeisA094291Ties
lake env leanchecker FrontierMath.OeisA094291Ties
```

On November 29, 2026 we compared the three OEIS entries with Greenberg's Lemma 8 and searched for earlier proofs using the sequence identifiers, the tie values and the longest-common-subsequence formulation. Greenberg's formula already detects a tie for an individual input. We found no previous public identification of all tie indices with A081009 in these searches. [Dated source record](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A094/A094291.seq) · [Greenberg's paper](https://arxiv.org/abs/cs/0301030)
