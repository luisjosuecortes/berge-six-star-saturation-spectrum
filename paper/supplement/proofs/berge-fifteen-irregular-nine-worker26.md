# Exclusion of the degree-nine branch at order fifteen

Let E be a finite simple three-uniform Berge-K1,6-saturated
hypergraph. Write d(v) for the degree of a vertex, N(v) for its
open shadow neighborhood, c(v,u) for its codegree, and

    D = sum_v (10-d(v)) = 10|V|-3|E|.

Assume |V|=15, D<=30, and d(v)<=9 for every vertex. We prove that
every vertex has degree at most eight. The separate maximum-eight
exclusion is supplied by the coordinator; this proof closes the
entire degree-nine branch, including irregular degree-nine vertices.
It uses a regional weighted cover rather than a complete classification
of irregular local link types.

## 1. Regional threshold and shadow budgets

For an arbitrary vertex set Q, let Y be its degree-nine vertices and
W,L,K,J its vertices of degrees at most eight, seven, six, five,
respectively. Denote the cardinalities by y,w,l,k,j and write
D_Q=sum_{x in Q}(10-d(x)). Under the degree-nine cap on Q,

    y+w=|Q|,   j<=k<=l<=w,
    |Q|+w+l+k+j<=D_Q.

The last inequality follows by charging a base unit of defect at
each vertex and one additional unit at each of the four thresholds.
It is important here that the right side is the defect in Q, not
the global defect. The new literal statements are `FifteenNine.nine_partition`,
`FifteenNine.threshold_mono`, and `FifteenNine.regional_threshold`.

A wide vertex has at least six shadow neighbors; a weak vertex has
degree at most five. Call a degree-nine vertex regular if it belongs
to the core of some `RegularNineBlock`. The previously compiled
`degree_nine_regular_block_local_strong` implies that any irregular
degree-nine vertex has a weak wide shadow neighbor: otherwise every
wide vertex in its closed neighborhood would have degree at least
six, and the localized regular-block theorem would apply. The
center itself cannot be weak, as it has degree nine. This is
`FifteenNine.irregular_nine_has_weak_wide`.

Every weak wide vertex can have at most two degree-nine neighbors,
by the previous `weak_wide_nine_neighbor_bound`. Thus if every member
of Y has a weak wide neighbor in Q, then y<=2j. More generally, if
every weak wide vertex in Q has at most b degree-nine shadow neighbors,
then y<=bj. Indeed, the actual nine-set is contained in the union of
the actual degree-nine shadow-neighbor families of the weak wide
vertices in Q; the union cardinality is at most the sum of their
cardinalities. This establishes `FifteenNine.weak_wide_cover_count`
and `FifteenNine.weak_wide_cover_two`, without assuming unique
coverage or disjointness of the neighbor families.

We also use the weighted codegree bound at any vertex a. Let H_a
be the subset of N(a) of degree at least eight and Y_a the subset
of degree nine. Every shadow neighbor contributes at least one
unit to the sum of codegrees; a high neighbor contributes at least
two, and a degree-nine neighbor at least three. The codegree sum
identity therefore gives

    |N(a)|+|H_a|+|Y_a| <= sum_{u in N(a)} c(a,u) = 2d(a).

The lower bound on codegrees uses the previously certified literal
high-degree and degree-nine link theorems and codegree symmetry.
This is `FifteenNine.shadow_weighted_budget`.

## 2. Existence of the first regular block

Suppose some vertex has degree nine but no regular block exists.
Take Q=V. Every degree-nine vertex is irregular, so its weak wide
neighbor belongs to Q and y<=2j. On the other hand, D<=30 and
|Q|=15 give w+l+k+j<=15. Since y+w=15, we have

    y>=l+k+j>=3j.

Together with y<=2j this forces j=0 and y=0, contradicting the
existence of a degree-nine vertex. Therefore a regular block exists
whenever a degree-nine vertex exists. The theorem is
`fifteen_regular_block_exists_of_nine`.

## 3. Sharpened weak-wide capacity in a block exterior

Fix a regular block with four-vertex core C and two-vertex port
set P. Let Q=V\(C union P). Its cardinality is nine. The block's
defect is at least ten, hence D_Q<=20. The argument below does not
assume that all other degree-nine vertices are regular.

Any high vertex outside the block avoids the entire block, by
`RegularNineBlock.outside_high_not_adjacent`. Also every exterior
vertex, regardless of degree, avoids the four core vertices,
because the closed neighborhood of each core vertex is locked
inside C union P.

Take a weak wide vertex a in Q. It belongs to L. Each of its low
shadow neighbors lies either in L\{a} or in P: it cannot belong
to the core, and it cannot be a itself. Thus, writing B_a for
its low shadow neighbors,

    |B_a| <= (l-1)+2 = l+1.

The low and high neighbor families partition N(a), so the weighted
codegree bound of Section 1 yields

    2|N(a)|-|B_a|+|Y_a| <= 2d(a) <= 10.

Since |N(a)|>=6 and |B_a|<=l+1, this gives

    |Y_a|+1 <= l.

The new theorem `FifteenNine.exterior_weak_wide_capacity` proves
this subtraction-free inequality for each actual exterior weak
wide vertex. It does not require that the low neighbors really
use both available ports. Those two ports are only an upper bound
on possible exterior low-shadow incidences.

## 4. Existence of a second regular block if an exterior nine exists

Suppose Y in Q is nonempty but there is no regular block disjoint
from C union P. Every degree-nine vertex in Q must then be
irregular. Indeed, if such a vertex belonged to a regular core,
the existing regular-block disjoint-or-equal theorem would imply
that its block is disjoint from the first block, since equality
of the two closed six-sets is impossible for an exterior vertex.

By Section 1 an exterior degree-nine vertex has a weak wide
shadow neighbor. Since it is high, it cannot see the first block,
so the witness is also in Q. Consequently y<=2j. The regional
threshold budget at |Q|=9 and D_Q<=20 gives

    w+l+k+j<=11,    y+w=9,
    y>=l+k+j-2.

Combining this with y<=2j and k>=j gives l<=2. Now Section 3
shows that each weak wide vertex in Q has at most one
degree-nine neighbor, so the improved cover bound is y<=j.
If l<=1, Section 3 in fact gives zero capacity, hence y=0,
contradicting nonemptiness. Thus l=2, and the lower budget becomes

    y>=k+j>=2j.

Together with y<=j it forces j=y=0, again a contradiction.
Therefore an exterior degree-nine vertex forces a second
disjoint regular block. This is
`fifteen_second_regular_block_of_exterior_nine`.

Notice that the proof does not assert that all exterior nine
vertices are individually regular; it proves the existence of a
second regular block whenever there is any exterior nine. This
is sufficient, and avoids the longer local irregular-case
analysis in worker6's conventional proof.

## 5. The actual exclusion

Assume a degree-nine vertex exists. Section 2 supplies a regular
block. If there is an exterior degree-nine vertex, Section 4
supplies a disjoint second block, which contradicts the existing
`fifteen_two_regular_blocks_impossible` theorem. Otherwise all
exterior degrees are at most eight, which contradicts the existing
`fifteen_regular_block_no_exterior_nine_impossible` theorem.

This proves the principal literal statement

```
theorem fifteen_defect_thirty_no_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=15)
    (hD : totalDefect E <= 30) (hmax : forall v, degree E v <= 9) :
    forall v, degree E v <= 8
```

in `CampaignII/BergeFifteenIrregularNine.lean`. It applies also
when D<30, and uses no enumeration or unverified numerical
certificate. The maximum-eight branch and the global residue
wrapper remain the coordinator's work; this module supplies the
exact degree reduction they need. The proof uses the established
local regular-block theorem, the two compiled fifteen-vertex
regular-block exclusions, and the prior literal codegree bounds.
No assertion of literature priority is made.

## 6. Verification

The new module was checked using Lean 4.19.0, CPU5 affinity,
`lean -j1` and a 75-second timeout per attempt. The first attempt
exposed one dependent-substitution elaboration error, corrected
in the new source. The second attempt compiled successfully with
exit code zero, no warnings, and eleven public theorem axiom
reports. Ten use exactly `[propext, Classical.choice, Quot.sound]`;
the threshold-monotonicity theorem uses only `[propext, Quot.sound]`.
The final theorem signature is printed in the log. No old source,
root import, old module, or dependency cache was edited or rebuilt.
Logs and exits are in
`formalizacion/verificacion/corte10/berge-fifteen-irregular-nine-{01,02}`.
The coordinator was sent the exact signature for composition with
the maximum-eight exclusion. Integration and author-distinct
review are separate tasks.
