# Kernel-certified local exclusions for the next three defect classes

Let E be a finite simple three-uniform Berge-K1,6-saturated
hypergraph on n vertices. Write d(v) for the degree, N(v) for the
open shadow neighborhood, and D for the total degree defect
sum_v (10-d(v)) = 10n-3|E|. All statements below use actual finite
vertex sets, actual incident edge families and literal Berge witnesses.
The degree cap of a star-free system is ten. In this note, a high
vertex means degree at least eight, a low vertex degree at most seven,
a weak vertex degree at most five, and a wide vertex shadow size at
least six. Narrow means shadow size at most five.

The new module is `formalizacion/CampaignII/BergeNextDefectExclusions.lean`.
It establishes the local exclusions needed for total degree defects
21 in residue three, 22 in residue four, and 23 in residue five.
The coordinator owns the global arithmetic wrapper and positive
inventory; neither is edited here.

## 1. Regular degree-nine blocks with twelve units of extra defect

Let Z be an isolated vertex set, all of whose vertices have degree
at most nine, and assume D <= |Z|+12. Let W,L,K,J be the subsets
of Z of degrees at most 8,7,6,5 respectively. The established
threshold inequality gives

    |Z| + |W| + |L| + |K| + |J| <= D.

If |L| >= 5 and J is nonempty, the inclusions L subset W and
J subset K show that all twelve extra units are exhausted:
|L|=|W|=5, and |K|=|J|=1. In particular there is no degree-eight
vertex in Z. This is `five_low_with_degree_five_extra12`.
The earlier proof for |Z|=12 and D<=24 used precisely this budget;
the new theorem removes those separate restrictions.

Fix v in Z of degree nine. Its link is K5 minus one pair. If a
codegree-four neighbor a were wide, it would have an exterior
neighbor u outside the closed six-set of v. The established exact
crossing-incident lemma forces d(a)=5: its incident family consists
of the four common spokes through v and a single crossing edge e.
The exterior u has codegree one to a and is low. Of the four spoke
leaves K=N(v)\{a}, at most one lies in e, since e contains a and u.
Each member of K outside e has codegree one to a and is low. Thus
a,u and at least three spoke leaves are five distinct low vertices
of Z, including the weak a. The preceding budget excludes degree
eight. The remaining possible spoke leaf has codegree at most two
to a; it cannot have degree nine (such a neighbor has codegree at
least three), hence is low as well. This gives six distinct lows,
a contradiction. Isolation keeps every vertex used here in Z.
This proves `degree_nine_four_neighbor_narrow_extra12`.

Consequently the three codegree-four neighbors of v are narrow.
Their closed neighborhoods equal that of v. Together with v they
form the locked four-core C, with the two endpoints of the missing
link pair as ports. The core triples are forced by narrow-triangle
saturation, and the port spokes follow from the codegree-four
spoke identity. At least one port is wide by the degree-nine wide
neighbor theorem. This is the literal construction in
`degree_nine_locked_core_extra12`.

Suppose one of its wide ports a is weak. By the established weak
port link lemma its incident family is exactly the three required
spokes plus at most two extra edges, none of the extra edges
having both other vertices in C. Wideness forces a crossing
edge, and the existing two-extra-edge argument supplies a low
exterior vertex x. There is at most one extra internal edge,
and it must meet the other port b. Such an internal edge can
contain at most one core leaf. A crossing edge avoids the locked
core. Thus at least two of the three core leaves have codegree
one to a and are low. In addition b is low: if b were high, its
five shadow neighbors would lie in the block and it would see
a, but every common edge would be an extra internal edge at a,
giving codegree at most one, contrary to the high-degree bound.
The two core leaves, a,b,x give five distinct lows, with weak a.
The budget again eliminates degree eight. Every core leaf has
codegree at most two to a, so none has degree nine, and all three
are low. This would give six lows. Hence the weak wide port is
impossible (`LockedNineCore.weak_wide_port_impossible_extra12`).

The established strong-port completion now applies to every wide
port. A narrow second port has no exterior neighbor and cannot
see the wide first port (its link forbids a mixed core/exterior
pair). Its link is forced to consist of all six core pairs. Both
ports are therefore regular, of degrees six or seven, with at
least one degree seven. The four core vertices have degree nine
by the complete-core-and-port incidence bound and the cap nine.
This proves `LockedNineCore.regularize_extra12` and
`degree_nine_regular_block_extra12` for arbitrary isolated Z with
D<=|Z|+12. It is a generalization of the frozen proofs in
`BergeEightDeficit.lean`, not a change to those proofs.

## 2. Small regular-block exclusion

A regular port has at most one incident edge whose other vertices
are not both in its core. This follows from its exact link family:
all core pairs, optionally one exceptional disjoint pair. The
literal erase-center map on incident edges is injective, so the
exceptional filtered family has cardinality at most one.
This proves `regular_port_crossing_card_le`.

For an exterior vertex x of a regular block, every incident edge
avoids its four locked core vertices. Edges wholly outside the
block inject, by erasing x, into the pairs on the other n-7 exterior
vertices. Every remaining incident edge meets one of the two ports,
and is in that port's exceptional family. Counting the union of
these two families gives at most two further edges. Therefore

    d(x) <= choose(n-7,2)+2.

This is `regular_block_exterior_degree_bound`; no small-order or
defect hypothesis is required.

Now suppose 9<=n<=11, maximum degree nine and D<=n+12. If a
degree-nine vertex exists, Section 1 (Z=V) gives a regular block.
Its six vertices contribute at least ten to the defect. Every
exterior vertex is low, by the earlier outside-high exclusion:
a high exterior vertex cannot see the block and cannot fit five
shadow neighbors among the remaining at most five vertices.
Consequently D>=10+3(n-6). Comparing with D<=n+12 gives n<=10.
For n=9 or 10, the exterior degree bound above gives d(x)<=5.
Thus D>=10+5(n-6)>n+12, a contradiction. This establishes
`small_extra12_no_nine`, which proves maximum degree eight
under these hypotheses, with no lower-degree assumption.

At n=11 the previous `small_max_eight_defect` yields D>=2n+3=25,
contradicting D<=23. At n=10 the same putative bound D<=22
forces at most two low vertices by the threshold budget with
max degree eight. The earlier `small_max_eight_few_low_defect`
then gives D>=2n+4=24. These contradictions prove the main local
theorem `ten_eleven_extra12_excluded`: for 10<=n<=11 and maximum
degree at most nine, D>=n+13.

## 3. The last order-nine endpoint without any enumeration

At n=9, maximum degree nine, D<=21, Section 2 gives maximum
degree eight. The previous few-low theorem excludes at most
two lows (D>=22). The threshold budget now forces exactly
three lows and none of degree <=6. Thus six vertices have degree
eight and three have degree seven. Every vertex has at least
five shadow neighbors, by the link-pair bound.

Write L for the three lows and H for the six highs. A wide
degree-seven vertex p has its exact K4 plus K2 link. The
exceptional pair has codegree one at p, so both endpoints are
low and the pair must equal L\{p}. Its four-core S is disjoint
from L, hence contained in H. The six pairs of S lift to triples
through p, so S is a shadow clique. This is
`wide_seven_core_three_lows`.

Here is a direct shortcut avoiding the shadow-complement case
split and parity analysis. If two different wide centers p,q
have four-cores S,T, they lie in the six-set H, so S and T
intersect. If they differ, |S union T|>=5. A common high x
is adjacent to every other vertex of S union T by the two
complete links, and to both p and q. The centers lie outside H,
so x has at least (5-1)+2=6 distinct shadow neighbors. This
contradicts its degree eight. Thus all wide centers have the
same four-core (`wide_seven_cores_equal`). Every wide center
has shadow contained in S union L.

Choose a high v outside that common core; such a vertex exists
because |H|=6 and |S|=4. By shadow symmetry none of its neighbors
can be wide, because a wide vertex would have v in its shadow,
which is contained in S union L. If no wide center exists,
instead choose any high vertex, and the same narrow-neighbor
condition holds automatically. All vertices, including every
exterior vertex of the closed six-set of v, have at least five
shadow neighbors. Apply `small_degree_eight_cut_impossible`:
the cut from the five narrow neighbors of v to the three exterior
vertices has capacity at most four, whereas the exterior needs
at least 3*(6-3)=9 cut incidences. Contradiction.

This proves `nine_max_eight_three_low_impossible` and the
unconditional local cap-nine exclusion `nine_extra12_excluded`:
if n=9 and every degree is at most nine, D>=22. The proof is
purely structural, not a finite hypergraph enumeration.

## 4. Precise scope and global handoff

The two principal certified signatures are

```
nine_extra12_excluded E hs (hn : Fintype.card V = 9)
  (hmax : forall v, degree E v <= 9) : 22 <= totalDefect E

ten_eleven_extra12_excluded E hs
  (hn10 : 10 <= Fintype.card V) (hn11 : Fintype.card V <= 11)
  (hmax : forall v, degree E v <= 9) :
  Fintype.card V + 13 <= totalDefect E
```

For arbitrary saturated systems at these three orders, the earlier
degree-ten alternatives handle the remaining cap-ten case. An
isolated degree-ten six-set gives m=20+choose(n-6,3), so D is
27,28,20 at n=9,10,11, respectively. A nonisolated degree-ten
center gives D>=3n-1, excluding D=21,22,23 respectively. Thus
none of the three target local pairs occurs.

For the global wrapper, the sharp bound 7r<=5D restricts a
residual of residue three and D=21 to orders 3,9,15; residue
four and D=22 to orders 4,10; residue five and D=23 to orders
5,11. The complete systems at orders 3,4,5 have defects 27,28,20.
The local 9,10,11 cases are now excluded. At order 15 and D=21,
the earlier `fourteen_fifteen_no_ten_gap` excludes max degree
nine; for a stripped residual, 7r+43|H_cross|<=5D excludes a
crossing degree-ten vertex, and isolated blocks were removed.
Equivalently, if one works with a size-minimal residual, any
isolated degree-ten block could be deleted, contradicting
minimality. These final reduction/assembly steps are supplied
to the coordinator, who owns the global wrapper; they are not
asserted as a new global Lean theorem in this module. No positive
inventory is changed. No claim of literature priority is made.

## 5. Validation

Lean 4.19.0, CPU5 affinity, one Lean thread, 75-second timeout
per attempt, existing pinned cache only. Attempts 01 and 03
encountered local reference or command-modifier errors. Attempt
02 certified all regular-block arguments and the order-ten/eleven
theorem. Attempt 04 certified the complete new module, including
the order-nine proof, exit 0 without warnings. All fourteen
public theorem axiom reports contain only `[propext,
Classical.choice, Quot.sound]`. The final signatures are printed.
No root import, old module, seed, or Mathlib cache was rebuilt or
edited. Logs and exit codes are under
`formalizacion/verificacion/corte10/berge-next-defect-exclusions-{01,02,03,04}`.
Independent review and integration remain separate tasks.
