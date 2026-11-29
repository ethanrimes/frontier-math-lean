# The first difference between A401730 and A401732

The sequences first differ at **index 10**, where A401730 has **50,726,876,775,575** and A401732 has a larger value. The entries already list this integer as a witness and ask which witness is least. The proof rules out every smaller difference and identifies all nine common entries below the witness. I found no earlier exclusion in exact-identifier and witness searches across OEIS, Exa, trureturing, Left to Solve, and GitHub. [A401730](https://oeis.org/A401730) [A401732](https://oeis.org/A401732)

Write an admissible integer as `n = ∏ p^e(p)`, where its prime support `S` is the set of primes with `0 < e(p) < p`. Put `R = ∏_{p∈S} p`, let `W(p)` be the product of all primes below `p`, and define

```text
N = Σ_{p∈S} e(p) · R/p
D = Σ_{p∈S} e(p) · W(p).
```

The rational sum `Σ e(p)/p` equals `N/R`. For each `p∈S`, all terms of `N` besides `e(p)R/p` vanish modulo `p`, and that remaining term is nonzero modulo `p`. Hence `N/R` is reduced. A401730 asks for `D | N`, and A401732 asks for `D = N`.

Set `B = 50,726,876,775,575`. If `n ≤ B`, then `|S| ≤ 45` because `2^46 > B`. Each summand of `N` is at most `n`: use `e(p) ≤ p^e(p)` and bound the product of the other distinct primes by the product of their corresponding prime powers. Thus `N ≤ 45n`. For `n > 1` and `D | N`, positivity gives `D ≤ N`. If `S` contained some `p ≥ 47`, then the corresponding summand of `D` would be at least `W(47) = 13,082,761,331,670,030 > 45B`. This restricts all candidates to the 14 primes below 47. The case `n = 1` has `N = D = 0` and belongs to both sequences.

The certificate first enumerates the possible prime supports. For a fixed support, each summand of `N` is at most `R`, and `D ≥ Σ W(p)` over that support. If `|S|R < Σ W(p)`, then `N < D`, which excludes divisibility on that support. The checker discards these supports and takes the positive exponents below `p` on each remaining support. It discards a branch when its partial product is at least `B`. Adding a prime `p` with positive exponent `e` updates the partial product, radical, numerator and comparison value by

```text
(n, R, N, D) ↦ (n · p^e, R · p, N · p + e · R, D + e · W(p)).
```

Every surviving leaf satisfies `N ≤ D` or `D ∤ N`, so divisibility forces equality whenever the product is below `B`. At each leaf with equality the checker verifies membership in the list of nine common entries. At the bound itself, `B = 5^2 · 7^4 · 11^3 · 13^3 · 17^2` gives `N = 135504 = 2 · 67752 = 2D`.

The nine common smaller entries are 1, 2, 10, 15, 225, 5,005, 25,050,025, 4,340,324,450, and 125,375,375,125. Lean checks the defining equality at each entry and the cardinality of the list as a finite set. It also verifies that 627,503,752,500,625 belongs to A401732, so that sequence has a tenth term.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA401730`. The declaration `FrontierMath.OeisA401730.first_difference_at_index_10` certifies the witness, the equal sets of smaller entries, their cardinality, and the existence of a later A401732 entry. The finite search is split across four modules and checked by Lean's kernel with `decide +kernel`. [Lean theorem](Proof.lean) [Finite checker](OeisA401730Certificate.lean)

[A401730 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A401/A401730.seq) · [A401732 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A401/A401732.seq)
