# OEIS A400888 — an explicit family of odd values

A400888 asks whether the contents of its corrected Stern vectors attain every positive integer. The entry already states that every positive even integer occurs and lists 1 at index 2. The following family produces four of the five odd residue classes modulo 10. Together with the even values stated by OEIS, this covers at least nine residue classes modulo 10. The surjectivity conjecture remains open here. [A400888](https://oeis.org/A400888)

For every integer $s\ge2$,
$$
a(15\cdot 2^{s-1}-2)=s\gcd(s-2,10).
$$
In particular, every odd $s\ge3$ with $s\not\equiv2\pmod5$ occurs at this explicit index.

Write $S$ for Stern's diatomic sequence and $n=15\cdot2^{s-1}-2$. The pair $(S(m),S(m+1))$ is $(3,4)$ at $m=14$. Passing to $2m+1$ sends $(p,q)$ to $(p+q,q)$. After $s-2$ such steps, passing to $2m$ sends $(p,q)$ to $(p,p+q)$, giving $n$ and the pair $(4s-5,4s-1)$. [A002487](https://oeis.org/A002487)

Set $p=4s-5$ and $q=4s-1$. A400888 defines its top-to-bottom word $V(n)$ as the reversal of A000361's bottom-to-top word $W(n)$. The October 21, 2026 formula in A000361 gives digits directly in the order of $V(n)$. The Lean proof takes this source identification as given. The formula gives the $j$-th digit as $(((jp-1)\bmod q)+1-p)\bmod2$. Write $j=bs+u$ with $0\le b\le3$, $0\le u<s$, and $j<q$. Then $4j+1=bq+(4u+b+1)$ with $1\le4u+b+1\le q$. Since $p=q-4$, the residue $(jp-1)\bmod q$ equals $q-(4u+b+1)$, and the digit is $b\bmod2$. Thus the column is $0^s1^s0^s1^{s-1}$. [A400888](https://oeis.org/A400888) · [A000361](https://oeis.org/A000361)

Reading this word from $(1,1)$ as prescribed by A400888 gives $(P,Q)=(s^4+2s^2,s^3+s^2+2s+1)$. The word contains $2s$ zeros and $2s-1$ ones. Its corrected vector is therefore $s(A,B)$, where $A=s^3+2s-2$ and $B=s^2+s+4$. The identities $A+(s-2)=(s-1)B$ and $B=(s-2)(s+3)+10$ give the claimed gcd by the Euclidean algorithm. [A400888](https://oeis.org/A400888)

## Reproduction

From the repository root, run:

```sh
lake build FrontierMath.OeisA400888Partial
lake env lean problems/oeis-A400888/Proof.lean
```

The checked theorems `specialIndex_formula`, `special_columnWord`, `family_gcd` and `odd_values` use $t=s-2$ as the parameter. [Lean proof](Proof.lean)

## Source and priority checks

The checked source snapshot was the OEIS data repository at commit `6b5fcbcdef742e465f12f6805141455f6ca298eb`. The full A400888 entry publishes an eventual family $8k+6$, the single-run-pair family at indices $3\cdot2^r-2$, and a repetition identity. The four-run word and the odd-value family above do not appear in the entry. Independent evaluation from A000361's modular formula agreed with all 96 terms in the pinned A400888 entry and with the stated column word and gcd for $2\le s\le101$. [A400888](https://oeis.org/A400888) · [A000361](https://oeis.org/A000361)

Searches by entry identifier, sequence title, surjectivity, and the exact gcd expression found the original conjecture and related column-word entries. Searches targeting GitHub, trureturing, and Left to Solve surfaced no earlier proof of this four-run result. The comparison is limited to located public sources.
