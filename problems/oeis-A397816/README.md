# A logarithmic lower bound for properly colored paths in two Hamiltonian paths

Color one Hamiltonian path blue and a second Hamiltonian path red on the same set of $n$ vertices. An edge present in both orders is available in both colors. Let $a(n)$ be the minimum, over all pairs of orders, of the maximum number of vertices in a vertex-simple path with alternating edge colors. One may fix the blue order by relabeling the vertices. Alejandro Lizardi asks whether $a(n)$ tends to infinity. [OEIS A397816](https://oeis.org/A397816) · [Question in the author's v3 paper](https://github.com/alejlizardi/Periapsis_papers/blob/88743c93101d3992957889e5101ba10abe848aca/union-two-hamiltonian-paths-v3/union_two_hamiltonian_paths_v3.tex#L1215-L1231)

**Yes.** For every $n\ge1$,
$$
\left\lceil n/2\right\rceil\le 5^{a(n)-1}.
$$
In particular $a(n)\ge 1+\lceil\log_5\lceil n/2\rceil\rceil$. The paper gives an upper bound of order $\sqrt n$ and conjectures a matching order of growth. The logarithmic bound settles the divergence question. The sharp rate remains open.

## Reaching many vertices from one source

Number the positions in each order from 1. To match every vertex of an even interval, pair its first two vertices, its next two, and so on. Use the following matchings.

- For **odd** $n$, take the first blue vertex $s$. Match the blue path leaving only $s$ uncovered. Choose any vertex $t$ at an odd position of the red path. The intervals on either side of $t$ both have even length, so the red path has a matching leaving only $t$ uncovered.
- For **even** $n$, take the first red vertex $s$ and any vertex $t$ at an even red position. The red intervals between these vertices and after $t$ have even length. Match all red vertices except $s,t$, and take a perfect blue matching.

When $s\ne t$, the union of the two matchings has just two degree-one vertices, $s$ and $t$. Every other vertex has degree two. The component starting at $s$ is therefore a simple path ending at $t$. Its edges alternate because a matching contains at most one edge at each vertex. Parallel edges of different colors can form isolated two-cycles and do not affect the endpoint argument. If $s=t$ in the odd case, use the one-vertex path.

For each pair of orders this gives **one fixed source with at least $\lceil n/2\rceil$ reachable endpoints**. The matching can change with the endpoint. Lizardi's matching-union and prescribed-exposure lemmas supply the underlying constructions. The counting argument uses all positions of the eligible parity. [Matching lemmas in v3](https://github.com/alejlizardi/Periapsis_papers/blob/88743c93101d3992957889e5101ba10abe848aca/union-two-hamiltonian-paths-v3/union_two_hamiltonian_paths_v3.tex#L1011-L1056)

## Counting endpoints

Let $L$ be the maximum number of vertices in a properly colored simple path in the chosen pair of orders. All the endpoints just constructed lie within $L-1$ ordinary edge steps of $s$. Each vertex has at most four neighbors, two per order. Allow a stationary step as a fifth choice so shorter walks can be padded to $L-1$ steps. There are at most $5^{L-1}$ possible endpoints. The inequality follows for each pair of orders and hence for their minimum.

## Formal statement and source check

The theorem `long_path` states that $n>2\cdot5^r$ forces an alternating simple path on more than $r+1$ vertices for **every** pair of Hamiltonian orders. The theorem `forced_length_tends_to_infinity` gives the uniform divergence statement in quantifier form. The proof checks simplicity, both edge colors, the matching construction in both parities, and the finite count. [Main theorem](../../FrontierMath/OeisA397816.lean) · [Pairings](../../FrontierMath/OeisA397816Pairings.lean) · [Matching paths](../../FrontierMath/OeisA397816Matchings.lean) · [Counting](../../FrontierMath/OeisA397816Counting.lean)

On November 29, 2026, we checked OEIS, the author's v2 and v3 papers and companion repository, and indexed literature and public proof searches under the sequence identifier and graph-theoretic wording. Version 3 explicitly lists divergence as its main open problem. We found no prior public proof of divergence. [Companion repository](https://github.com/alejlizardi/pc-paths-hamiltonian)

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA397816`. The principal declaration is `forced_length_tends_to_infinity`. [Lean source](Proof.lean)

[A397816 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A397/A397816.seq)
