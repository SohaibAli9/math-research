# Avoiding affine equations over the field of three elements

This supplies a more general defect argument than
[MATCHING.md](MATCHING.md). Its graph consequences are in
[INDEPENDENT.md](INDEPENDENT.md). The statements below concern a
system of linear constraints. They do not assert that every cubic
graph can be converted into such a system with the required degrees.

Each row is an affine form in finitely many variables over the
field of three elements. We want an assignment making **every
row nonzero**. Each variable occurs with nonzero coefficient in
at most three rows. There is no bound on row length. A row is
joined to another in the *row graph* if they share a variable.
We write nonzero field elements as signs.

## 1. Reductions

A constant zero row is impossible. Discard nonzero constant rows
and unused variables. Treat connected components of the row graph
separately. In a connected system with no constant rows, if there
is any obstruction then the whole system is inclusion-minimal
among impossible row sets and every variable occurs three times.

Indeed, in an inclusion-minimal impossible set every variable
present must occur in three rows. Otherwise drop the rows on that
variable, satisfy the rest and assign the variable last, avoiding
at most two forbidden values. The chosen set therefore contains
every row adjacent to it, proving the assertion.

If one row r separates the row graph, split it at r. For each
component of the graph minus r keep that component and the part
of the linear terms of r supported there. Each variable belongs
to just one side, since each occurs three times. Write the
original form as

    b + L_1 + ... + L_h.

The whole system is impossible if and only if there are constants
b_j summing to b such that **each** side is impossible with its
own added row b_j + L_j.

For necessity, assignments satisfying all the other rows exist by
minimality. Their choices on different sides are independent and
the sum above always vanishes. Hence L_j has just one possible
value among solutions of its side before adding the row. Negate
that value to obtain b_j. Conversely, if all the augmented sides
are impossible, an assignment satisfying the other rows forces
every b_j + L_j to vanish, as needed. For homogeneous systems it
suffices to take all b_j zero, by the zero-preserving symmetry
of negating all variables on one side.

## 2. Classification without a separating row

**Theorem.** Assume the row graph is connected with no cut vertex,
all rows are nonconstant, and every variable occurs in three
rows. First combine proportional columns. After rescaling their
variables, replace any collection of identical columns by one
column whose variable is the sum of those variables. This has the
same attainable row vectors. If two remaining columns have the
same support, the system is soluble.

In all other cases an impossible system is precisely one of the
following. Permuting and scaling rows or variables by nonzero
constants has no effect on feasibility. Variables may also be
translated.

1. **Three rows.** Their linear parts are proportional and the
   three forbidden values of the common linear form are distinct.
2. **Four rows.** The linear parts span dimension two and represent
   all four different one-dimensional directions in that span.
   The four affine equations setting the rows to zero have a common
   solution.
3. **A cycle.** There are k variables for k at least three, with a
   unary row on each variable and a binary row between each pair
   of consecutive variables in cyclic order. Translate so the
   unary rows forbid zero. The binary rows must have zero constant
   term and impose an inconsistent cycle of signs on the variables
   restricted to the two nonzero values.
4. **Six rows on four variables.** Each unordered pair has one
   binary row. The six constraints are equivalent to proper
   three-colouring of K4 after independent permutations of the
   three labels at the variables.

We prove the list is exhaustive. Its obstructions are direct.
Case 2 covers the two-dimensional quotient by the four lines
through one point. In case 3, with both variables nonzero, a
row ax + by must be nonzero exactly when ax equals by. Multiplying
these ratios around the cycle detects inconsistency.

## 3. Moving a defect and comparing two assignments

In a minimal obstruction we can arrange for any specified row
to be zero and every other row nonzero. Call the zero a defect.
Let a column with coefficients a_i,a_j,a_k meet a defect at i.
Denote row values by y. The two values y_j/a_j and y_k/a_k
must be opposite. If they were the same, adding that common value
to the variable would repair all three rows. Thus we can move
the defect from i to j by adding -y_j/a_j to the variable. The
new value at i is -a_i y_j/a_j, the value at k changes sign and
all other values are unchanged. Any walk in the row graph can
be followed in this manner.

If two columns have exactly the same three rows, the opposite
sign rule, applied with the defect successively at each row,
gives the same coefficient ratios on the two columns. Thus they
are proportional, proving the same-support assertion.

**Rigidity.** Two assignments with the same single defect r have
row-value vectors proportional outside r.

Compare their ratios at all other rows. At a triple containing
r the ratios of the two remaining rows agree by the opposite
sign rule. When the two defects follow the same walk, each
move transfers the ratio at the new defect to the old one.
Every other ratio is unchanged, since negating both values
does not change their ratio.

Consider a column triple T not containing r. At least two of
its members can be reached from r without first visiting one
of the other two. Indeed if all first arrivals were at the
same member, deleting that member would separate r from the
others. Take such a walk to one of the reachable members.
The ratios at the other two positions of T have not changed,
so they were equal at the start. Doing this for two possible
first arrivals proves equality of all three ratios. Thus on
every edge away from r the ratios agree, and the graph minus
r is connected. This proves rigidity.

## 4. Counting the rows on a shortest incidence cycle

Suppose there are at least five rows and keep just one column
per support as above. No two columns can share two rows i,j.
Indeed move a defect from i to j by the two different columns.
The two distinct third rows change sign in just one assignment
each, while there is a fifth row unchanged in both. This
contradicts rigidity at j.

Consider the bipartite incidence graph of rows and columns. It
has a cycle. Otherwise it is a tree with at least two column
vertices, and a row on the path between them is a cut vertex
of the row graph. Choose a shortest cycle with k columns, so
k is at least three. In cyclic order the column supports on
this cycle are

    {r_i, r_(i+1), w_i}.

The w_i are outside the cycle, since another incidence on the
cycle would give a chord. They are all different, since an extra
shared row between two nonconsecutive columns would yield a
shorter cycle by taking the shorter connecting arc. Consecutive
columns cannot share two rows either.

Move the defect from r_0 once around the cycle. Every w_i
changes sign once. Any row outside the displayed supports
would stay fixed, contradicting rigidity on returning to r_0.
Thus there are **exactly 2k rows**.

For k at least four there can be no further column. Assign each
of its three rows to a cycle column containing that row. The
three choices are distinct, since two common rows are impossible.
Two chosen columns have cyclic distance at most floor(k/3).
Their selected rows are therefore at distance at most
2 floor(k/3) + 2 in the incidence graph without the further
column. Using it to close a shortest path yields a cycle of
length at most 2 floor(k/3) + 4, strictly less than 2k.

For k equal to three, a further column cannot contain a row r_i.
It would then already meet two cycle columns and have to obtain
both remaining rows from the third one. Thus the only possible
extra column consists exactly of w_0,w_1,w_2. If present, each
row is now a binary row on a different pair of the four variables.
If absent, or for k at least four, we have the cycle system
of case 3.

## 5. The remaining algebra

For three rows the result follows from the same-support rule.
For four, rank one cannot give a minimal obstruction of size
four. Rank at least three cannot give an obstruction either.
In rank four prescribe all row values to be one. In rank three
prescribe arbitrary signs to three independent rows. The last
affine form cannot vanish on all eight sign choices since these
affinely span the three-dimensional space.

In rank two the zero sets are four affine lines on a plane of
nine points. A repeated line is redundant. Two parallel ones
leave a third parallel line whose three points cannot be
covered by two nonparallel lines, and including the third
parallel line would make the fourth redundant. Thus there are
four different directions. To cover the plane they must be
concurrent. Indeed the four line sizes sum to twelve. If no
point lies on four lines, the six pair intersections use up
at least four of the twelve incidences beyond the first ones
at the covered points. This follows by counting a triple point
as three pair intersections at a cost of two incidences and a
double point as one at a cost of one. This proves case 2.

For the cycle in case 3, a nonzero offset in a binary row would
forbid only one of the four pairs of nonzero labels. Remove
that row and choose a value for its first endpoint different
from the one in that forbidden pair. Travel along the remaining
path. Each row allows a choice at the next variable, so the
cycle is soluble. With zero offsets the sign calculation above
is exact.

Finally in case 4 each pair row forbids a bijection of labels,
say y = f_ij(x) in the direction from variable i to variable j.
Fix a label x at i. Each other variable j has two choices, omitting
f_ij(x). If the bijection on any edge jk does not carry the
two remaining labels at j onto the two remaining labels at k,
choose a label at j whose forbidden mate is already omitted
at k. Colour the remaining vertex different from i,j,k next,
and k last. Both have a choice. Thus in an obstruction we must
have f_jk(f_ij(x)) = f_ik(x) for every such choice of x,j,k.
Transporting labels from i to each other vertex by f_ij now
turns every forbidden bijection into equality. This proves
case 4 and completes the classification.

## Independent finite check

[ternary.cpp](verification/ternary.cpp) checks the no-cut-vertex
classification with three through six rows and up to four effective
columns. It chooses all distinct column vectors of weight three
after scaling the first nonzero coefficient to one. For each matrix
it computes the set of allowable offsets by starting with all sign
vectors and taking the union of the three translates along each
column. This is simply enumeration of the attainable output vectors.

In the last three obstruction types the impossible offsets are
exactly the column space, by the translation arguments above.
The three-row case instead tests the three different forbidden
values. The check compares these predictions with direct translation
for every offset. It does not impose a rank bound or assume the
columns have different supports.

| Rows | Matrices | Offsets tested across matrices | Impossible |
|---:|---:|---:|---:|
| 3 | 15 | 405 | 24 |
| 4 | 2,456 | 198,936 | 792 |
| 5 | 87,680 | 21,306,240 | 0 |
| 6 | 902,400 | 657,849,600 | 129,600 |

```bash
g++ -std=c++20 -O3 -march=native verification/ternary.cpp -o "$D/ternary"
"$D/ternary"
```
