# Quadratic growth of the triangular inventory row sums

The current OEIS entry for [A402613](https://oeis.org/A402613) describes the growth rate as unknown and reports approximately quadratic behavior in the first 10,000 terms. Write R(n) for row n's sum, indexing the rows from zero. The underlying [inventory triangle A032531](https://oeis.org/A032531) writes, in cell (i,k) for 0 ≤ k ≤ i, the number of earlier cells with value k. Earlier cells include earlier cells of the current row.

**Theorem.** For each n ≥ 0, with N = n(n+1)/2,

$$
\frac{N(n+1)}{2n+1}\le R(n)\le N+n .
$$

In particular R(n) has order Θ(n²), with liminf R(n)/n² ≥ 1/4 and limsup R(n)/n² ≤ 1/2. The bounds leave open whether R(n)/n² converges.

**Proof.** Among the N cells strictly before row n, let S count those whose value is at most n. Let H be the set of column labels k ≤ n that occur **as values** more than n times among these N cells. The occurrences of distinct labels are disjoint, and all these labels are small, so S ≥ (n+1)|H|.

Every one of the N−S large cells records more than n preceding occurrences of its column label k. Those occurrences all precede row n, and k < n because the cell lies in an earlier row. Hence k belongs to H. Each column occurs at most once per row, so each label in H accounts for at most n large cells. Consequently N−S ≤ n|H| and (n+1)N ≤ (2n+1)S.

In row n, each of the S small values from prior rows contributes one to the count in the unique column bearing its value. Therefore R(n) ≥ S. Each of the N earlier cells contributes at most once. Within the current row, a cell can contribute only to a later column bearing its value, and the last cell has no later column. The extra contribution is therefore at most n. This gives the upper bound, including at n=0. ∎

The Lean development defines the triangle by well-founded recursion, proves the inventory rule, and proves the counting bounds in `prefix_bounds`, `rowSum_le`, and `twice_prior_card`. The concrete theorem `quadratic_bounds` packages the simpler integer inequalities n(n+1) ≤ 4R(n) and 2R(n) ≤ n(n+1)+2n.

A search on 2026-11-29 for both sequence identifiers, inventory-triangle row sums, quadratic bounds, and Lean formalizations located the OEIS observation but no prior proof of the quadratic lower bound. Local source searches of mathlib, Google DeepMind’s Formal Conjectures, and Lean Open Problems turned up neither identifier nor the phrase “triangular inventory.” This is a limited search and does not establish priority.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA402613`. The principal declarations are `quadratic_bounds`, `prefix_bounds`, `rowSum_le`. [Lean source](Proof.lean)

[A402613 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A402/A402613.seq)
