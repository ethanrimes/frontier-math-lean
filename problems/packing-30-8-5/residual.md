# A removable pair and the residual configuration

Choose a mate pair $x,y$ in a hypothetical 42-block packing on 30 points. Delete the two points and their fourteen incident blocks. The remaining incidence structure is a symmetric $(28_5)$ configuration. It has 28 points and 28 blocks, every block has five points, every point lies in five blocks, and no two points occur together twice. Indeed, each of the 28 surviving points was in seven blocks, including one through $x$ and one through $y$.

Join two surviving points in a graph $L$ when they share no surviving block. The seven old blocks through $x$ yield a partition of the surviving points into seven cliques of size four, called the rows. The blocks through $y$ give seven columns of size four. Each row meets each column in at most one point. The other edges of $L$ form a perfect matching, the surviving mate pairs. The edge sets of all fourteen cliques and the matching are disjoint. Conversely, any symmetric $(28_5)$ configuration whose graph admits such an edge decomposition can be extended to 42 blocks by adjoining $x$ to the rows and $y$ to the columns.

**The residual configuration determines its extension up to exchanging $x$ and $y$.** To prove this, identify every point with its occupied cell in the seven-by-seven row and column array. Each point's mate lies in a different row and column. Consider a four-clique in $L$.

- If three of its cells lie in one row, a point outside that row could meet at most two of the three, one in its column and one through its matching edge. Thus the four cells are the entire row. The same reasoning applies to a column.
- In every other case, the four cells contribute at most two row edges and two column edges. A matching contributes at most two further edges. To have all six edges of a clique, each of these bounds must be an equality. Thus the cells are the four corners of a rectangle with the diagonal pairs matched.

A point can lie in at most one such rectangle. Its mate determines the opposite corner and thereby the only two possible remaining corners. In particular, rectangles are vertex-disjoint.

Now consider another proposed extension of the same residual configuration. If it omitted one of the original row or column cliques, its six edges would still have to be covered in the new decomposition. Other original row and column cliques cover none of them. The vertex-disjoint rectangles can cover at most two of them, because any rectangle meets the omitted row or column in at most two points. The new matching can also cover at most two. This fails to account for all six edges. Hence every extension uses exactly the original fourteen cliques and then exactly the original matching.

The graph whose vertices are these fourteen cliques, with an edge for each shared point, is a simple four-regular bipartite graph with seven vertices in each part. It is connected because each component would require at least four vertices from each part. Its only bipartition, up to exchange, is the original one into rows and columns. This proves uniqueness.

In particular every automorphism of the residual configuration extends to the original packing, permuting or exchanging the fourteen added blocks according to its action on the two pencils. Once nontrivial symmetries are excluded on 30 points, the residual configuration at *every* mate pair must therefore be asymmetric as well. This is a written argument. [Symmetry exclusion and source for the open packing problem](README.md)
