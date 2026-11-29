# Reproduce the Q9 seed-neighborhood search

The inputs are the 131 snakes of 191 edges and the 1,042 snakes of 190 edges
reported by Orland et al. The extractor downloads the archive from the
Caltech repository at commit `46c765399353a588ea50444a5d6610f53102b1c2`, verifies
its SHA-256 digest, and extracts the Q9 vertex columns. The C++ program verifies
every seed and checks any new witness by testing all vertex pairs.

- [Data at the pinned commit](https://github.com/Math-AI-Caltech/Snake-in-the-Box/tree/46c765399353a588ea50444a5d6610f53102b1c2)
- [Search methods and record provenance](https://arxiv.org/abs/2607.15270v3)

From the repository root, with Python 3.11 or newer and a C++17 compiler:

```sh
python3 tools/snake_seeds.py > /tmp/snake_q9_seeds.txt
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic tools/snake_search.cpp -o /tmp/snake_q9_search
/tmp/snake_q9_search windows < /tmp/snake_q9_seeds.txt
/tmp/snake_q9_search tails < /tmp/snake_q9_seeds.txt
```

Use `python3 tools/snake_seeds.py --archive /path/to/record_snakes.csv.zip` if you
have the pinned archive available locally. Its SHA-256 digest is
`7bd8ca971a52e6534670b6802d885f53bad0c31a6ba7117f2ba84ee458acb58e`.
The extracted input digest is
`c0a91a54a1905256c7b30d95d6559f3eba72b78f596810c147a23fc94b2a82be`.

In `windows` mode, the program searches all windows of width 1 through 24
edges. An interior refill preserves both anchors and all vertices outside the
window. A tail refill preserves one anchor and the opposite side of the seed,
and can change the terminal vertex. The program also searches the reversed
seed's tail. Adding a possible vertex is ruled out exactly when it would meet
a fixed exterior vertex, repeat a vertex, or create a chord.

In `tails` mode, the program trims independently between 1 and 12 vertices
from each end and preserves the remaining central segment. It enumerates each
tail up to the required combined gain over that central segment. If a new
path is longer than the 193 vertices required, its tails can be shortened to
exactly that length. The occupied and closed-neighborhood masks enforce that
the two new tails neither share vertices nor have any edges between them.

Expected replay counts are 5,056,428 single-window cases and 168,912 two-tail
trim cases. The latter compares 111,428,280 length-eligible tail pairs. Neither
search found a snake of 192 or more edges. These counts exhaust only the two
specified neighborhoods of the published seeds.
