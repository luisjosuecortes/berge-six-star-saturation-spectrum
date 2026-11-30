# Exact arbitrary-order spectrum through total degree defect twenty

Let E be a finite simple three-uniform Berge-six-star-saturated
hypergraph on n vertices, with m edges. Write d(v) for the degree,
N(v) for the open shadow neighborhood, and

    D = sum_v (10-d(v)) = 10n-3m.

All degrees are at most ten by the established literal degree theorem.
The present proof establishes the complete existence classification
through D=20, at arbitrary orders, and excludes the weak-degree cases
at residual orders fourteen and fifteen under the no-ten hypothesis.
It uses the already certified sharp residual reduction and prior
positive seeds, not a new enumeration of finite hypergraphs.

## 1. Weighted wide-neighbor budget

Let Y be the degree-nine vertices, W the vertices of degree at most
eight, L those of degree at most seven, K those of degree at most six,
and J those of degree at most five. Write their cardinalities as
y,w,l,k,j. Assume in this section that all degrees are at most nine.
Then y+w=n, j<=k<=l<=w, and the established threshold budget gives

    n+w+l+k+j <= D.

Call a vertex wide if it has at least six shadow neighbors. Every
wide vertex is low by the high-degree shadow theorem. Every degree-nine
vertex has a wide neighbor. Split the wide vertices into S (degrees
six and seven) and T (degrees at most five). The previous literal
codegree bounds imply that a vertex of S can see at most four
degree-nine vertices and a vertex of T at most two. Indeed the latter
has at least six shadow neighbors each contributing one unit of
codegree, and each degree-nine neighbor contributes at least three
units in total, whereas its degree is at most five and hence its
codegree sum is at most ten. The former bound is the established
low-degree nine-neighbor bound. Thus

    y <= 4|S|+2|T| <= 4(l-j)+2j.

The formal proof takes the literal union of the shadow-neighbor
families indexed by S and T; their cardinality is bounded by the sum
of the individual cardinalities. No assumption of unique coverage is
needed. This is `LowDefect.weighted_nine_cover` and
`LowDefect.weighted_nine_low`.

## 2. Elimination of weak wide vertices at a near-dense budget

Suppose D<=n+9, Y is nonempty, and J is nonempty. A degree-nine
vertex has a wide neighbor, and the previously certified theorem
`wide_three_low` gives l>=3. Since j>=1 and
w+l+k+j<=9, nesting implies 2l+2j<=9. Hence l=3, j=1 and w<=4.
This is `LowDefect.weak_profile`.

In fact no weak vertex can be wide in any no-ten system with l=3
and w<=4. To see this, suppose a is weak and wide. Since a belongs
to L, at most two members of L can be its shadow neighbors (a is not
its own neighbor). Put H=N(a)\L and Y_a={x in N(a):d(x)=9}. Then
|H|>=4. Every shadow neighbor contributes at least one to the
codegree sum at a. A high neighbor contributes at least two, and
a degree-nine neighbor contributes at least three. Summing these
three nested charges gives

    |N(a)|+|H|+|Y_a| <= 2d(a) <= 10.

But |N(a)|>=6 and |H|>=4, so |Y_a|=0. Every vertex of H therefore
has degree exactly eight, and H is contained in W\L, of size at
most one. This contradicts |H|>=4. The argument also applies when
J is not a singleton; its hypotheses are only the stated counts.
It is certified as `LowDefect.no_weak_wide_of_profile`.

If J is empty there is trivially no weak wide vertex. Combining both
cases proves `near_dense_wide_strong`: at D<=n+9 in a no-ten system
with some degree-nine vertex, every wide vertex has degree at least
six. Narrow vertices of low degree need not be excluded.

## 3. Regular-block theorem with only a strong-wide hypothesis

The earlier theorem required minimum degree six throughout the
vertex set. Here its construction is adapted to require only that
every wide vertex have degree at least six, together with maximum
degree nine. Let v have degree nine. Its link is a complete graph
on five neighbors with one missing pair p. Every other neighbor
(the three not in p) has codegree four with v. If such a vertex a
were wide, the strong-wide assumption would give degree at least
six; the established codegree-four crossing theorem would then
exclude wide shadow. Thus all three are narrow. Their closed
neighborhoods agree with that of v by the established narrow
codegree-four closed-neighborhood identity. Together with v they
form a locked core C of four vertices; p consists of the two ports.
The established spoke theorem supplies the required port triples.
The core triples follow by saturation of narrow shadow triangles.
The degree-nine wide-neighbor theorem gives at least one wide port.

Such a port has degree at least six by hypothesis, so the strong-port
theorem completes its six core pairs and gives its one disjoint
exceptional pair, of codegree one at its endpoints. If the other
port is also wide the same reasoning applies. Otherwise it is narrow,
and cannot have an exterior neighbor by the narrow-port inside lemma.
Nor can it see the wide port: a triple witnessing that adjacency
would have its third vertex in C, contradicting the wide port's
no-mixed-pair property. Its shadow is exactly C, and all six core
pairs are forced by the narrow-port completion lemma. It consequently
has degree six. Each core has degree at least nine from the complete
core and port incidences, and at most nine by hypothesis. This
constructs `RegularNineBlock` without assuming that narrow vertices
elsewhere are of degree at least six. The formal declarations are
`degree_nine_locked_core_strong_wide`, `locked_core_regular_strong_wide`
and `degree_nine_regular_block_strong_wide`. They reuse the earlier
literal constructions under the strictly weaker wide-vertex premise.

## 4. Small no-ten orders: a genuine negative theorem

Let 7<=n<=11 and assume all degrees are at most nine. Suppose
D<=n+9. If no degree-nine vertex exists, the previously certified
`small_max_eight_defect` gives D>=2n+3>n+9. Otherwise Sections 2 and 3
give a regular block A=C union P. Its six vertices contribute at
least ten to D. Every exterior vertex is low: a high exterior
vertex would avoid A entirely and could not have five shadow
neighbors on the remaining at most five vertices. Thus

    D >= 10+3(n-6) = 3n-8.

Together with D<=n+9 this gives n<=8. But an exterior vertex avoids
the four locked core vertices irrespective of its degree. It has
at most n-5<=3 shadow neighbors, so the link-pair bound gives
degree at most three. Its defect is therefore at least seven, and

    D >= 10+7(n-6) > n+9   (n=7 or 8),

a contradiction. Hence `no_ten_small_defect_gap` proves
D>=n+10 at every order seven through eleven, under maximum degree
nine. This excludes the previously outstanding n=7,m=18 and
n=8,m=21 no-ten cases, as well as the corresponding cases
D=n+9 at orders nine, ten and eleven. Degree-ten alternatives are
handled separately below.

## 5. The weak cases at orders fourteen and fifteen

Suppose 14<=n<=15, all degrees are at most nine and D<=n+9.
If Y were empty then D>=2n, impossible. If J were nonempty, the
weak profile of Section 2 would give l=3,j=1,w<=4. No weak wide
vertex exists, so weighted coverage gives y<=4|S|<=4(l-j)=8.
But y=n-w>=10, impossible. Consequently every degree is at least
six. The already certified `fourteen_fifteen_min_six_defect`
then gives D>=26, contradicting D<=n+9<=24. Thus
`fourteen_fifteen_no_ten_gap` proves D>=n+10 throughout the
no-ten order band 14..15, including all weak-degree profiles.
In particular it excludes n=14,D=23 and n=15,D=24 whenever the
degree cap is nine. For a stripped residual of either target
order, the sharper crossing budget
7n+43|H_cross|<=5D excludes crossing degree-ten vertices, and the
absence of isolated six-blocks excludes isolated degree-ten vertices.
This last implication is an immediate application of the existing
sharp bound; the new theorem itself retains the explicit cap nine.

## 6. Exact global existence classification

Use the previously certified `arbitrary_defect_reduction_sharp`:
every realization has a saturated residual of order r, edge count
m0, unchanged D, with 7r<=5D, n=r+6c and m=m0+20c. For D<=20,
r<=14. It suffices to classify these possible residual pairs.

* For r<=6, saturation forces every triple. Thus m0=choose(r,3),
  and the defects at r=0,1,2,3,4,5,6 are respectively
  0,10,20,27,28,20,0. Only the indicated defects at most twenty
  survive. This uses `tiny_saturated_edge_count`, proved directly
  by the isolated-small-set completion theorem on the whole vertex
  set.
* For 7<=r<=11, if a degree-ten closed six-set is isolated, the
  previously certified `small_isolated_ten_edges` gives
  m0=20+choose(r-6,3). These yield D=10,20,27,28,20 in order,
  so the admissible values are again among the claimed classes.
  If a degree-ten closed six-set is nonisolated, the earlier
  `small_crossing_ten_defect` gives D>=3r-1. Under D<=20 and
  r>=7, necessarily r=7 and D=20. But D+3m0=10r excludes this
  arithmetic pair. With no degree ten, Section 4 gives D>=r+10;
  D<=20 and D congruent to r modulo three leave only
  (r,D)=(7,19) or (8,20).
* If r=12, the established first-six-edge-deficits exclusion for
  orders divisible by six applies: D<=20 and integral m0 imply
  m0>=34, hence m0=40 and D=0, inconsistent with r=12 and the
  sharp residual bound. If r=13 or r=14, the sharp bound and
  divisibility force D=19 or D=20 respectively. They have the
  same residues as the already admitted cases.

These cases are arithmetic substitutions into proved inequalities,
not an enumeration of candidate graphs. The necessary classes
are invariant under adding six vertices and twenty edges. They are
also sufficient: the complete triple systems on respectively
zero, one, two and five vertices give defects 0,10,20,20; the
previously certified seven-vertex, seventeen-edge seed gives defect
19. The existing `realize_from_defect_seed` theorem pads each to
every larger order of the same residue, with the edge count fixed
by D+3m=10n. No seed is regenerated.

Thus the exact statement for all natural n,m,D with D+3m=10n and
D<=20 is

| D | n modulo 6 | least n |
|---|---|---|
| 0 | 0 | 0 |
| 10 | 1 | 1 |
| 19 | 1 | 7 |
| 20 | 2 | 2 |
| 20 | 5 | 5 |

There are no other possibilities. In Lean,
`FirstTwentyDefect n D` expresses exactly these five alternatives,
and `arbitrary_first_twenty_defect n m D hD hd20` is the unconditional
iff with `ArbitraryRealized n m`. The formal proof concerns existence,
not uniqueness of all realizations in the listed classes.

## 7. Verification and scope

New module `formalizacion/CampaignII/BergeLowDefectBand.lean`.
The argument uses the earlier small-order shadow constraints and the
sharp residual bound, together with the previous literal positive
seed interfaces. It takes a shorter route than the complete irregular
local classification in worker6's conventional proof: the weighted
budget near D<=n+9 excludes weak wide vertices directly by codegree
incidence. For the larger cases it addresses the weak-degree issue
in worker27's note. No claim of literature priority is made.

The first compile exposed dependent substitution and arithmetic
elaboration errors, fixed in the new module only. The second compile
using Lean 4.19.0, CPU3 affinity, `lean -j1` and timeout 75 seconds
passed (exit 0, no warnings). Fifteen main theorem axiom reports
contain only the permitted foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`); the padding arithmetic lemma
uses only `propext` and `Quot.sound`. The exact principal signatures
are printed. No historical source, root import or dependency cache
was edited or rebuilt. No numerical or witness enumeration was
performed. Logs and exits are in
`formalizacion/verificacion/corte10/berge-low-defect-band-{01,02}`.
Independent review and integration remain separate tasks.
