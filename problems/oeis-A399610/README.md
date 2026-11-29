# Infinitely many terms of OEIS A399610 have two composite neighbors

Patrick Kitabgi asks for integers $k$ such that both $d(k-1)+d(k)$ and $d(k)+d(k+1)$ are squares, where $d(m)$ is the largest proper divisor of $m$. The entry asks whether there are infinitely many terms, whether further exceptions to the twin-prime pattern occur, and whether further examples have composite $k+1$. Hugo Pfoertner gave the example 29,057,286 and reported it as the only example of the latter kind through one billion. [Original questions](https://oeis.org/A399610) · [Source snapshot](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A399/A399610.seq)

**All three answers are yes.** One example is $k=64{,}129{,}416{,}966$. The two square roots are 211,874 and 203,042. The following construction gives such a $k$ above every bound, with 5 dividing its left neighbor and 7 dividing its right neighbor. [Lean proof](../../FrontierMath/OeisA399610.lean)

## Reducing the divisor conditions to two squares

Set $k=210j+6$. The least divisors greater than one of $k-1,k,k+1$ are respectively 5, 2 and 7. For instance, $210j+7$ is divisible by 7 and has no divisor between 2 and 6 because it is coprime to 2, 3 and 5. Dividing by the least divisor greater than one gives the largest proper divisor. The three largest proper divisors are therefore $42j+1$, $105j+3$ and $30j+1$.

It suffices to solve $x^2=147j+4$ and $y^2=135j+4$. Eliminating $j$ gives $(7y)^2-5(3x)^2=16$. Multiplying $7y+3x\sqrt5$ by $(9+4\sqrt5)^4=51841+23184\sqrt5$ preserves this equation and gives the integer update
$$
x'=51841x+54096y,\qquad y'=49680x+51841y.
$$

To keep the original two square conditions, use the accompanying update
$$
j'=5374978561j+38154976xy+152758272.
$$
Expanding $(x')^2$ and $(y')^2$ and substituting the old equations gives $147j'+4$ and $135j'+4$, respectively. These polynomial identities suffice for the formal proof.

The starting state $(j,x,y)=(0,2,2)$ satisfies both equations. Each iteration strictly increases $j$. From the first iteration onward both neighbors have nontrivial factorizations $5(42j+1)$ and $7(30j+1)$. This yields unboundedly many terms with two composite neighbors.

## Verification and prior-publication check

The theorem `unbounded_composite_neighbors` quantifies over arbitrary bounds and uses the greatest proper divisor as defined by divisibility and maximality. The separate theorem `explicit_term` checks the numerical example. Run `lake build FrontierMath.OeisA399610` followed by `lake env leanchecker --fresh FrontierMath.OeisA399610`.

On November 29, 2026, searches of the OEIS entry, mathematical discussions, public proof repositories and indexed papers by the sequence ID, Pfoertner's example, the divisor conditions and the new witness turned up the previously reported exceptions. We found no earlier public proof of this infinite family or of the sequence's infinitude.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA399610`. The principal declaration is `unbounded_composite_neighbors`. [Lean source](Proof.lean)
