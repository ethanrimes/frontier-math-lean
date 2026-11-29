# Additional prime-factor gaps for shifted Pythagorean triples

[OEIS A396959](https://oeis.org/A396959) asks whether the relation (z−x)(z−y) = 2s² admits additional realized values beyond s = 1, 2, 3, 6. Here x ≤ y ≤ z are the sorted counts of prime factors, with multiplicity, of the sides of an original primitive right triangle. Its shifted counts must form another primitive right triangle.

**Answer.** The additional values 5, 10, 12, 15, and 20 occur. They yield target hypotenuses 37, 53, 65, 73, and 97. In particular the target hypotenuse can be composite. These witnesses resolve the existence of further values of s. Infinitude of the qualifying indices, of the realized s, and of the realized prime hypotenuses are separate questions.

| s | Euclidean parameters (u,v) for the original triangle | Sorted counts | Shift | Target triple | (z−x,z−y) |
|---:|---|---|---:|---|---|
| 5 | (14,436,794,368, 3,976,441,165) | (3,26,28) | 9 | (12,35,37) | (25,2) |
| 10 | (11,484,004,352, 7,997,219,951) | (5,22,30) | 23 | (28,45,53) | (25,8) |
| 12 | (62,277,025,792, 30,895,966,183) | (4,27,36) | 29 | (33,56,65) | (32,9) |
| 15 | (22,330,474,496, 22,330,454,813) | (6,13,31) | 42 | (48,55,73) | (25,18) |
| 20 | (41,943,040,000, 41,943,020,317) | (4,11,36) | 61 | (65,72,97) | (32,25) |

For each pair, the original sides are A = u²−v², B = 2uv, and C = u²+v². Their prime factorizations follow.

**s = 5**

- A = 192608947285209962199 = 3^21 · 7^2 · 11 · 719 · 47513.
- B = 114814126831110717440 = 2^24 · 5 · 1721 · 24061 · 33053.
- C = 224233115962623076649 = 15601 · 81349721 · 176681569.

**s = 10**

- A = 67926829012082497503 = 3^20 · 92503 · 210601.
- B = 183680217442370453504 = 2^24 · 7 · 17 · 37^2 · 337 · 199417.
- C = 195837882901427382305 = 5 · 24889 · 43237 · 122849 · 296273.

**s = 12**

- A = 2923867215116353637775 = 3^22 · 5^2 · 7 · 397 · 1341101.
- B = 3848217765694901583872 = 2^32 · 29 · 487 · 2423 · 26183.
- C = 4832988667878512816753 = 13 · 756253 · 18604913 · 26422729.

**s = 15**

- A = 879061071589047 = 3^9 · 31 · 43 · 2129 · 15737.
- B = 997299303371553898496 = 2^25 · 11^3 · 691 · 2789 · 11587.
- C = 997299303371941318985 = 5 · 761 · 1933 · 4513 · 172553 · 174121.

**s = 20**

- A = 1651129325219511 = 3^9 · 67 · 1252030751.
- B = 3518435557753487360000 = 2^27 · 5^4 · 11 · 23^2 · 61 · 118163.
- C = 3518435557753874780489 = 17 · 6869 · 409299949 · 73614857.

Each pair consists of coprime parameters of opposite parity, so it produces a primitive right triangle. Every primitive right triangle occurs in the joint enumeration [A046086](https://oeis.org/A046086), [A046087](https://oeis.org/A046087), [A020882](https://oeis.org/A020882). The enumeration orders first by hypotenuse and then by larger leg. A triangle with hypotenuse C has only finitely many predecessors, since both legs of each predecessor are at most C. Thus each witness has an OEIS index regardless of its rank within a tie. This argument proves existence and does not assert a smallest index.

The search chose u divisible by a high power of 2 and v = |3ᵇ−u|. This forces large prime-power multiplicities in both legs and allows direct checks of the remaining factors. Searches by sequence identifier, mathematical description, and in local copies of mathlib and Formal Conjectures located the OEIS observations and no solution of the further-values question. The search does not establish publication priority.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA396959`. The principal declarations are `realizes_5`, `realizes_10`, `realizes_12`, `realizes_15`, `realizes_20`. [Lean source](Proof.lean)

[A396959 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A396/A396959.seq)
