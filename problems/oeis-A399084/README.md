# The block lengths of A399084

The conjectured block lengths hold. The five initial blocks are singletons, and
each successive \(m\ge 2\) contributes four blocks of lengths \(m,1,m,1\).
A block here is a maximal strictly decreasing run of the sequence. [OEIS A399084](https://oeis.org/A399084)

## Proof

Suppose the current term is \(h\) and the visited terms are exactly
\(0,1,\ldots,h\). If \(\lfloor\sqrt h\rfloor=\lfloor\sqrt{h+1}\rfloor=m\)
with \(m\ge 2\), then the next terms, through the next complete interval of
visited values, are
\[
h+m,\ h+m-1,\ \ldots,\ h+1,\ h+m+1.
\]
Indeed, \(h-1\) has already appeared, so the rule jumps from \(h\) to \(h+m\).
The predecessors of \(h+m,\ldots,h+2\) are still unvisited when they are
considered. At \(h+1\) the predecessor \(h\) has already appeared, so the
rule jumps to \(h+1+m\). The visited terms now comprise exactly
\(0,1,\ldots,h+m+1\).

Let \(H_m=m^2+m-2\). Direct application of the rule gives the initial segment
\(0,1,2,3,4\), ending at \(H_2=4\) with a complete interval. At
\(h=H_m\) and \(h=H_m+m+1\), both \(h\) and \(h+1\) lie in
\([m^2,(m+1)^2)\). Applying the previous paragraph twice advances the
complete interval from \(H_m\) to \(H_m+2(m+1)=H_{m+1}\). This proves
the two copies of the displayed pattern for every \(m\ge2\) by induction.

The jump before and the jump after each descending list are strict increases.
The last term \(h+m+1\) of each pattern is followed by the first jump of the
next pattern, so it forms a singleton block. The prefix \(0,1,2,3,4\) is
strictly increasing and is itself followed by a jump. Since the \(H_m\)
increase without bound, these blocks exhaust the sequence.

## Source check

The Aug 26, 2026 OEIS revision 20 states the block-length claim as a
conjecture and suggests using the interleaved orbits of the block tops.
Searches by the accession and the block-length description, including
trureturing, GitHub, and Left to Solve, surfaced the original OEIS entry and
no separate resolution. [OEIS revision history](https://oeis.org/A399084/history)

## Lean verification

The Lean proof defines the greedy recurrence directly.
The theorem `block_length_conjecture` gives the exact terms and indices of
every block. Theorems `initial_singletons` and `maximal_blocks` check the
increases at block boundaries and the decreases in the interiors, and
`blocks_cover` shows that the initial terms and successive four-block
intervals cover all indices.

Run `lake env lean FrontierMath/OeisA399084.lean` from the project root.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA399084`. The principal declarations are `block_length_conjecture`, `maximal_blocks`, `blocks_cover`. [Lean source](Proof.lean)

[A399084 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A399/A399084.seq)
