# Lucas-odd integers and nonsquare binomial maxima

Geoffrey Caveney conjectured that every Lucas-odd integer belongs to A094350. **The inclusion holds.** A399306 consists of the integers whose minimal Lucas representation ends in 1 or in 1010. In the latter case deleting the final zero leaves a forbidden simultaneous use of Lucas weights 2 and 3. [Question and digit criterion](https://oeis.org/A399306) · [Target sequence](https://oeis.org/A094350) · [Numeration system](https://oeis.org/A130310)

The full characterization of A094350 gives exactly the endings 1 and $1010(0010)^k$ with $k\ge0$. Both A399306 endings occur in this description. The inclusion is strict: 41 has representation 10100010. The source already gave this example of strictness and left the inclusion open. [Complete argument and prior-publication check](../oeis-A094350/README.md)

From the repository root, run `lake build FrontierMath.OeisA399306`. The theorem `a399306_subset_a094350` applies to the original deletion rule for the greedy representation of every positive integer. Brown's classical uniqueness result for this representation is also checked in Lean. [Greedy representation](../../FrontierMath/OeisA399306Greedy.lean) [Lean source](Proof.lean)

[A399306 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A399/A399306.seq) · [A130310 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A130/A130310.seq)
