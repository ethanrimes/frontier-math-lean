# A386776 equals two exactly at primes

**No composite integer has exactly two qualifying divisors.** OEIS A386776 counts the positive divisors $d$ of $n$ satisfying $d^d\equiv d^n\pmod n$. Robert Israel asked whether a composite integer could have just the two qualifying divisors $1$ and $n$. [Original question](https://oeis.org/A386776)

For composite $n$, take any prime divisor $p$ and put $d=n/p$, so $d\ge2$. Fermat's little theorem gives $u^p\equiv u\pmod p$ for every integer $u$. Apply it with $u=d^{d-1}$ and then with $u=d$ to get
$$
d^{dp-1}
=(d^{d-1})^p d^{p-1}
\equiv d^{d-1}d^{p-1}
=d^{d-2}d^p
\equiv d^{d-1}\pmod p.
$$
Multiplying the congruence by $d$ gives $d^{dp}\equiv d^d\pmod{dp}$. The divisor $d$ is strictly between $1$ and $n$, so a composite index has at least three qualifying divisors. At a prime index the only divisors are $1$ and the index, and both qualify. [Lean proof](Proof.lean)

## Checking the result

Run `lake build FrontierMath.OeisA386776` from the repository root. The principal declaration is `FrontierMath.OeisA386776.eq_two_iff_prime`. The theorem `prime_complement` gives the congruence for every quotient by a prime divisor when the quotient is at least two. [Lean source](Proof.lean)

## Prior work

The pinned OEIS entry records the two qualifying divisors for prime indices and explicitly asks about composite indices. The linked table goes through index 10,000. Searches of indexed literature, Lean repositories, and the public AI Science Tracker on November 29, 2026 found no earlier classification of the composite indices. The proof uses the classical Fermat congruence. [Pinned OEIS entry](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A386/A386776.seq) · [AI Science Tracker](https://aisciencetracker.org/open-problems.html)
