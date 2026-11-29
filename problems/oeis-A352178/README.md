# Lower-bound improvements for power-of-two pair sums

For $n$ distinct integers, let $g(n)$ count the maximum possible number of
unordered pairs whose sum is $2^e$ for a nonnegative integer $e$.
Negative and zero integers are allowed as labels, and the sum must be positive.
Only unequal pairs count, and the formalization counts each pair in increasing
order of its labels. This is the unrestricted problem in
[OEIS A352178](https://oeis.org/A352178).

| Size | Lower bound in the linked table | New witness | Improvement |
|---:|---:|---:|---:|
| 117 | 357 | 358 | 1 |
| 248 | 883 | 885 | 2 |

The comparison is to the witnesses in
[Scheuerle's table linked by the OEIS entry](https://oeis.org/A352178/a352178_6.txt).
The related [consecutive-odd sequence A357574](https://oeis.org/A357574) gives 356
and 883 at these sizes, respectively, by maximizing the pair-count formula over
interval starts. The recent [Alekseyev paper](https://doi.org/10.1016/j.jcss.2025.103735)
determines $g(n)$ through $n=21$. The two witnesses here improve the stated
construction bounds at 117 and 248. Optimality is open.

For a consecutive odd set with first label $a$, the pairs summing to $2^e$
satisfy $i+j=2^{e-1}-a=t$, where $0\leq i<j<n$. Hence the number of pairs is
$\max(0,\min(n-1,\lfloor(t-1)/2\rfloor)-\max(0,t-(n-1))+1)$.
An interval of possible pair sums has width $4n-8$. If two different powers
lie in that interval, the smaller is at most $4n-8$, and the interval also has
a positive sum. Together these imply $-2n\leq a\leq 2n$. If only one power
lies in the interval, there are at most $\lfloor n/2\rfloor$ pairs.
These bounds make the comparison to consecutive odd sets a finite check.

The witness search started from Scheuerle's rows and proposed replacing one label
$a$ by an unused integer $2^e-b$ with $b$ another current label. Incremental
neighbor counts gave the change in score. A cooling schedule occasionally
accepted a decrease so the search could leave a local optimum. Witness
verification is independent of that search.

The Lean file [PowerSumPairs.lean](../../FrontierMath/PowerSumPairs.lean) contains
both full integer lists and existential theorems stating their cardinalities and
exact pair counts. The explicit pair count by sum gives an additional
cross-check. The 117-label witness is all odd integers from −99 through 115,
together with −111, −105, −103, 119, 121, 127, 129, 137, and 143.
The 248-label witness is the union of the odd integers in the inclusive
intervals [−231,−227], [−221,−211], [−207,239], [243,253], and [259,263],
plus the singleton labels −259, −243, −235, 267, 275, and 291.

| $2^e$ | $n=117$ | $n=248$ |
|---:|---:|---:|
| 1 | 0 | 0 |
| 2 | 53 | 116 |
| 4 | 54 | 117 |
| 8 | 55 | 118 |
| 16 | 57 | 120 |
| 32 | 56 | 124 |
| 64 | 48 | 116 |
| 128 | 32 | 100 |
| 256 | 3 | 68 |
| 512 | 0 | 6 |
| **Total** | **358** | **885** |

## Checking the result

From the repository root, run `lake build FrontierMath.PowerSumPairs`. [Lean source](Proof.lean)

[A352178 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A352/A352178.seq)
