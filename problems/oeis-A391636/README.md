# The fixed points of A088116

The positive fixed points are exactly \(36\cdot10^k\) and
\(1314\cdot10^k\) for \(k\ge0\). Zero is also fixed. This proves the
classification conjectured in A391636. [OEIS A391636](https://oeis.org/A391636) [OEIS A088116](https://oeis.org/A088116)

Let \(F(n)\) be the sum over the decimal digit positions of \(n\) of
the digit times the number left when that digit is deleted. Appending
a zero multiplies \(F(n)\) by ten. Deleting the appended zero gives
a zero contribution, and every other deletion leaves the appended zero
in place. A positive fixed point can therefore be analyzed after
stripping its trailing zeros. A single digit gives \(F(n)=0\), so
the stripped number must have at least two digits.

Write the stripped digits as \(d_0,\ldots,d_s\), from units to most
significant, with \(d_0>0\) and leading digit \(L=d_s>0\). For a digit
\(d_i\), let \(p_i\) be the sum of digits below it and \(q_i\) the sum
of digits above it. Expanding the deletion products gives
\[
10(F(n)-n)=\sum_{i=0}^s d_i(p_i+10q_i-10)10^i.
\]
A deleted digit above position \(i\) leaves \(d_i\) at weight \(10^i\).
A deleted digit below position \(i\) shifts it to weight \(10^{i-1}\).
Multiplication by ten gives the coefficient in the formula.

For every position below the leading digit, \(q_i\ge1\), so its
coefficient is nonnegative. If the lower digits summed to
\(R\ge10\), the leading coefficient \(L(R-10)\) would also be
nonnegative. In that case there are at least two nonzero lower
digits. The units coefficient is strictly positive because \(d_0>0\)
and \(q_0\ge 2\). Thus a fixed point must have \(1\le R\le9\).

Process the lower digits from the units upwards. The already processed
digit sum is \(p\), the remaining lower digit sum is \(r\), and the
carry is \(c\). For a possible next digit \(d\le\min(9,r)\), the balance
equation requires
\[
u=c+d[p+10(r-d+L)-10]\equiv0\pmod{10}.
\]
The new state is \(p+d,r-d,L,u/10\). At the leading digit the
test is \(r=0\) and \(c+Lp=10L\). The initial carry after a nonzero
units digit \(d\) is \(d(R-d+L-1)\). If this is zero, then \(L=1\)
and the remaining lower digits are zeros. Such a branch cannot
meet the leading-digit test because \(p=R\le9\). Thereafter the
carry stays positive on any compatible branch.

The carry never exceeds 200. Initially it is at most \(9\cdot18\).
In any later state \(p+r+L\le18\), so \(u\le200+9\cdot180\) and
\(u/10\le182\). For positive carries in this range define the rank
as \(4r\) plus the number of decimal digits of \(c\). A positive
next digit decreases \(r\), which outweighs any carry-length
increase. A zero next digit divides \(c\) by ten, decreasing its
decimal length. Thus the search terminates and exhausts every
possible stripped fixed point.

The following certificate enumerates the two successful branches.
Lists record decimal digits in units-first order.

~~~python
def search(p, r, leading, carry, digits):
    if r == 0 and carry + leading*p == 10*leading:
        yield (*digits, leading)
    for d in range(min(9, r) + 1):
        u = carry + d*(p + 10*(r-d+leading) - 10)
        if u > 0 and u % 10 == 0:
            yield from search(p+d, r-d, leading, u//10, (*digits, d))

answers = []
for total in range(1, 10):
    for leading in range(1, 10):
        for units in range(1, total+1):
            carry = units*(total-units+leading-1)
            if carry:
                answers.extend(search(units, total-units, leading, carry, (units,)))
assert answers == [(6, 3), (4, 1, 3, 1)]
~~~

The successful paths also satisfy the original definition directly.
For \(36\) the deletion sum is \(3\cdot6+6\cdot3=36\).
For \(1314\) the contributions are \(314,342,134,524\), totaling
\(1314\). Appending trailing zeros preserves the fixed-point
property.

## Source check

Searches using both accessions and the digit-deletion wording found
the OEIS conjecture and its cross-references. The searches also included
GitHub, trureturing, and Left to Solve. No independent classification
surfaced.

## Lean verification

The Lean proof `FrontierMath/OeisA391636.lean` verifies that the
recurrence equals the sum over literal digit deletions, proves
completeness of the carry search, evaluates its two successful
branches by kernel reduction, and proves the fixed-point
classification as a statement about natural numbers with
their decimal expansions.

Run `lake env lean FrontierMath/OeisA391636.lean` from the project root.

## Checking the result

From the repository root, run `lake build FrontierMath.OeisA391636`. The principal declaration is `fixed_points`. [Lean source](Proof.lean)

[A391636 as checked](https://github.com/oeis/oeisdata/blob/6b5fcbcdef742e465f12f6805141455f6ca298eb/seq/A391/A391636.seq)
