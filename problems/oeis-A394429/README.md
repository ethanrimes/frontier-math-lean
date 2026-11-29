# Seven-cycles for OEIS A394429

**The digit map in A394429 has infinitely many cycles of exact length seven.** The OEIS entry asks if any cycles have length greater than six. Nicolas Bělohoubek's linked construction gives infinite families for lengths two through six. The first member of the family below has 285,146 decimal digits. [Open question](https://oeis.org/A394429) · [Earlier constructions](https://oeis.org/A394429/a394429.txt)

Let $e=285145+1802488553k$ for any integer $k\ge0$. Put $T=10^e$, $M=36{,}049{,}771{,}070$, and $Q=\lfloor T/M\rfloor$. The seven entries of the cycle, in order, are the following linear functions of $Q$.

| First and last digits | Coefficient of $Q$ | Constant |
| --- | ---: | ---: |
| 1, 9 | 70,360,237,300 | 22,505,938,889 |
| 2, 1 | 97,634,679,800 | 31,230,141,071 |
| 1, 9 | 60,833,743,300 | 19,458,725,009 |
| 2, 9 | 79,534,341,200 | 25,440,434,699 |
| 2, 9 | 86,450,505,200 | 27,652,689,379 |
| 2, 1 | 106,507,380,800 | 34,068,227,951 |
| 2, 7 | 79,466,415,400 | 25,418,707,457 |

The modular exponentiations are
$$
10^{285145}\equiv 11{,}531{,}142{,}810\pmod M,\qquad
10^{1802488553}\equiv 25{,}234{,}839{,}750\pmod M.
$$
The product of these residues is congruent to the first residue, so $T=M Q+11{,}531{,}142{,}810$ for every $k$. Both exponentiations use repeated squaring with intermediates reduced modulo $M$.

For an entry $x$ in a row with digits $a,b$, its coefficients give $aT\le x<(a+1)T$ and $x\equiv b\pmod{10}$. This gives the leading digit $a$ and the final digit $b$. The map then sends $x$ to
$$
F(x)=a(x-aT)+b\frac{x-b}{10}.
$$
For each row and its successor, including the final row and the first row, the affine functions $x,y$ satisfy
$$
(10a+b)x=10y+10a^2T+b^2.
$$
This identity follows by substituting $T=M Q+11{,}531{,}142{,}810$ and comparing the coefficients of $Q$ and the constants. It implies $F(x)=y$. The seven expressions are pairwise distinct for $Q\ge1$ by comparison of their coefficients and constants, proving exact period seven. Each entry has $e+1$ digits, so distinct $k$ give distinct cycles.

The discovery search used the leading and trailing digits as an itinerary. Composing the seven affine branches makes the initial value a rational linear function of $T$. The digit bounds first test whether the itinerary is geometrically possible. The divisibility condition then becomes a modular equation for a power of ten. The Lean proof checks the resulting family directly using kernel-checked repeated squaring and arithmetic. [Lean proof](../../FrontierMath/OeisA394429.lean)

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA394429`. The principal declaration is `seven_cycle_family`. [Lean source](Proof.lean)

[A394429 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A394/A394429.seq)
