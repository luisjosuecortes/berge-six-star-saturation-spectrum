# Arbitrary-order positive coverage and exact bounded-defect reduction

**Scope.** Let a saturated system mean a finite simple three-uniform
Berge-K_{1,6}-saturated hypergraph. This note extends the existing
six-divisible coverage argument to all residues of the vertex order.
The degree bound, arbitrary-order padding, and exact bounded-defect
reduction are individually certified in the new Lean module
`BergeArbitraryOrderReduction.lean`. The analytic stub-switching
construction and the resulting uniform finite threshold are conventional
proofs. No new finite seed table or exhaustive enumeration is claimed.

## 1. Lower endpoint for all orders

Write n=|V|, m=|E|. Let A be the set of vertices of degree at most four,
and a=|A|. All triples on A must already be edges: otherwise adding such
a triple cannot create a six-star because each possible new center has
degree at most five after insertion. Hence a<=4, since a>=5 would force
each vertex of A to have at least six incident triples. Counting incidences
outside A, and retaining the edges entirely contained in A, gives

    3m >= 5(n-a)+3 binom(a,3).

For a=0,1,2,3,4 the right side is respectively 5n, 5n-5,
5n-10, 5n-12, 5n-8. Its minimum is 5n-12. Thus for n>=3,

    m >= L(n) := ceil(5(n-3)/3)+1 = ceil(5n/3)-4.       (1)

For n<3 there are no triples and the empty graph is saturated. The
case analysis proving (1) is kernel-checked in `arbitrary_order_lower`,
using the existing literal incidence counting and low-degree clique
theorems. In particular, the lower bound is not restricted to n=6q.

## 2. A block-avoiding linear construction with prescribed degrees

We use the switching lemma from
`pruebas/berge-k16-self-contained-spectrum.md`, restating its proof for
clarity. Partition a finite active vertex set into blocks of size at most
five. Prescribe a nonnegative integer demand d(v)<=5 at each vertex.
Let T=sum_v d(v), assume 3 divides T and T/3>225. Then there is a simple
linear triple system meeting each block in at most one vertex and having
exactly the prescribed degrees.

For the proof, form d(v) distinguishable stubs at v and partition the
stubs into triples. Minimize the number of unordered pairs of stubs within
one triple whose vertices lie in the same block. If e has such a pair,
choose one of its stubs at vertex a. The at most three blocks represented
in e have at most 15 vertices and 75 stubs in total. Thus at most 75 stub
triples meet those blocks. Choose a triple f meeting none of them, and
swap the chosen stub of e with any stub of f. Every new pair involving a
swapped stub now has vertices in different blocks. At least one forbidden
pair has been removed, and no forbidden pair has been introduced. This
contradicts minimality. Hence a partition without forbidden pairs exists,
and every projected triple is a genuine three-set.

Among partitions without forbidden pairs, minimize the excess pair
multiplicity sum, namely sum_{u<v} max(0,multiplicity({u,v})-1).
If a pair {a,b} repeats, choose a projected triple e={a,b,c} containing
it. Exclude the blocks of a,b,c and every vertex currently sharing a
triple with any of a,b,c. Each vertex is incident to at most five stub
triples, so its shadow has size at most ten. The excluded set has at most
3(5+10)=45 vertices, hence at most 225 stubs. Some triple f={x,y,z}
avoids this set, because there are more than 225 triples. Swap the stubs
at a and x. All new pairs {x,b},{x,c},{a,y},{a,z} meet distinct blocks,
are pairwise distinct, and were absent from the previous shadow. Removing
the old pairs decreases the excess sum by at least one because {a,b}
was repeated; the new pairs contribute no excess. This contradicts
minimality. The resulting triple system is linear and simple, and the
stub counts are unchanged. This is a finite minimization proof, not a
randomized search or an unchecked existence assumption.

## 3. Two five-vertex gadgets

The *local rank* at a vertex is the maximum number of distinct incident
edges that can be assigned distinct other vertices as leaves. A Berge
six-star exists precisely when some vertex has local rank at least six.

### Gadget F: surplus three

Take a three-vertex core C and two ports p,q. Include C and every triple
consisting of one port and two core vertices. There are seven edges.
Each core vertex has internal degree five and rank four: its link is
K_4 with the port-pair edge removed, and the cycle alternating the two
other core vertices and the two ports certifies rank four. Each port has
degree three and rank three from the triangle on the core. Thus the sum
of internal ranks is 18 and the sum of degrees is 21, a surplus of three.
Assign each vertex external demand five minus its internal rank, giving
one per core and two per port, seven in total.

Every missing internal triple contains both ports. At either port the
other port is not an old neighbor, so adding that missing triple extends
a five-witness at the chosen port after the external edges are attached.

### Gadget G: surplus one, permitting all residues modulo three

Take a center v and four leaves a,b,c,d. Include exactly the five triples
{v,i,j} where {i,j} is a pair of leaves other than {a,b}. Its center link
is K_4 minus one edge and contains a four-cycle, so its center rank is
four while its degree is five. At leaf i the internal link is a star
whose center is v and whose edges are {v,j} for each neighboring leaf j.
Choosing the distinct leaves j as representatives shows that each leaf's
internal rank equals its degree, two or three. The four leaf degrees sum
to ten. Hence G has five edges, sum of internal ranks 14, and sum of
internal degrees 15: precisely one surplus incidence. Its external
demands are one at v and five minus the internal degree at each leaf,
eleven in total.

Every missing internal triple can be inserted to create a six-star after
the external edges are attached. If it contains v, it must be {v,a,b};
at a, the vertex b is a new neighbor and can be used for the new edge.
Otherwise the triple consists entirely of leaves. Choose a leaf i in it
and another leaf j in it. If j is not an old neighbor, it is available.
If it is an old neighbor, the unique internal link edge {v,j} can use
v instead of j as its representative, and all other internal link edges
can still use their distinct leaf representatives. Thus j is available
for the new edge. The external edges use leaves outside the whole block,
so these local rearrangements preserve the full five-witness.

## 4. Attachment and saturation

Take disjoint blocks of type F and type G and any number of singleton
blocks. At every vertex prescribe external demand five minus its internal
rank (five for a singleton). Every demand is between zero and five. Apply
Section 2, and add the internal gadget edges. External edges meet each
block in at most one vertex and are linear. At a vertex, the leaves of
all external incident edges are outside its own block and those pairs of
leaves are disjoint from one another. Combining an internal maximum-rank
matching with one representative from each external incident edge gives
exactly five distinct leaves and edges. Conversely any matching has at
most the internal rank plus the number of external incident edges, which
is five. This proves star-freeness and full rank everywhere in the active
system.

Missing internal triples in F and G are handled in Section 3. A missing
triple spanning distinct blocks has a center i and another vertex j in
a different block. If j is not already a neighbor of i, use j for the new
edge and append it to a five-witness. If j is a neighbor, the unique old
edge through i,j is an external edge {i,j,k}. No other old external
edge through i contains j or k, by linearity, and neither belongs to the
internal block. Use k rather than j as that edge's representative, and
choose the other internal and external representatives as above. Then j
is unused and represents the new edge. This gives an actual six-witness.
Hence the active system is saturated and full rank, not just a system
having the correct degrees.

An isolated complete triple K_3^(3) may be added to this active system.
Its only possible triple is already present, and any missing mixed triple
has an active center and another vertex in the isolated component. The
active five-witness extends using that new neighbor, so the union remains
saturated. The complete six-block and the full-rank sparse twelve-block
are likewise valid padding summands by the existing literal union
theorems. The new `arbitrary_realized_add_full`,
`arbitrary_realized_pad_six`, and `arbitrary_realized_pad_twelve` prove
these transports for arbitrary base orders, without restricting n
modulo six. The twelve-block uses the existing certified sparse seed.

## 5. Ten consecutive bottom sizes at every sufficiently large order

Let n>=180, put N=n-3, and fix b in {0,...,9}. Choose j in {0,1,2}
with 5N+j divisible by three. Use b blocks of type F, j of type G,
and N-5b-5j singleton vertices in the active system; reserve the other
three vertices for the isolated complete triple. The external demand is

    T = 7b+11j+5(N-5b-5j) = 5N-18b-14j.

Since -18=0 modulo three and -14=1 modulo three, T is divisible by
three. There are enough vertices for the gadgets because N>=177 and
5(b+j)<=55. Moreover T>=885-162-28=695>675, so T/3>225.
The switching lemma applies uniformly. The total edge count is

    m = 7b+5j+T/3+1
      = (5N+j)/3+1+b
      = ceil(5(n-3)/3)+1+b = L(n)+b.

This proves, conventionally and without a finite witness table, that
every n>=180 has saturated realizations of all ten consecutive sizes
L(n),...,L(n)+9. In particular (1) is attained at all such orders,
not only at multiples of six. The same construction without the
isolated triple, with N=n, gives full-rank saturated realizations of
ceil(5n/3)+b for every n>=177 and b in {0,...,9}. The thresholds here
are sufficient, not asserted optimal.

## 6. Uniform bulk coverage and finite high-end reduction

Write n=6q+r with 0<=r<=5. Put

    ell_r=ceil(5r/3)-4,    L(n)=10q+ell_r.

Thus ell_0,...,ell_5 are -4,-2,0,1,3,5. For q>=30, every size in

    L(n) <= m <= L(n)+10(q-30)+9                         (2)

is attained. Indeed divide m-L(n)=10c+b with 0<=b<10.
Then c<=q-30, and n0=n-6c>=180. At n0 use the construction of
Section 5 with b, and append c complete six-blocks. The resulting
edge count is L(n0)+b+20c=L(n)+10c+b=m. This construction covers
all six residues of n, rather than merely a fixed deficit for all
large multiples of six.

For the high end define the total degree defect D=10n-3m, which is
nonnegative for every saturated system by the existing degree-ten
bound. The following exact finite reduction is kernel-checked.

Let H_iso be the set of degree-ten vertices whose closed shadow
neighborhood is isolated, and H_cross the other degree-ten vertices.
Every isolated degree-ten neighborhood is a complete six-block.
Every vertex in that block is itself degree ten and has the same
closed neighborhood. Thus H_iso is the union of disjoint six-blocks;
its size is 6c for some c. Let Z=V\H_iso be the remaining vertices.
An edge through a vertex in H_iso lies entirely in its isolated
six-block, so Z is isolated as well.

For each v in H_cross, nonisolation supplies a crossing edge at a
shadow neighbor. The existing crossing lemmas, which do not need an
order-divisibility hypothesis, imply that all five neighbors have
degree at most seven and that the sum of degree defects in this
six-vertex closed neighborhood is at least seventeen. Distinct
members v,w of H_cross have disjoint closed neighborhoods: w cannot
be a shadow neighbor of v since all such neighbors have degree at
most seven; the already certified exterior-high disjointness theorem
then applies. All these neighborhoods are contained in Z.

Writing h=|H_cross| and R for their disjoint union, we therefore have
|R|=6h and sum_{x in R}(10-degree(x))>=17h. Every vertex of Z\R
has degree at most nine, so contributes at least one unit of defect.
All degree defects are nonnegative, hence

    D >= 17h + |Z\R| = |Z|+11h >= |Z|.                  (3)

This is the new `arbitrary_residual_defect_bound`. In particular the
entire residual has order at most D, independently of the original
order. The factor eleven in (3) is 17-6, not merely a bound on
the number of crossing centers.

### Literal saturation of the residual

The new `isolatedRestriction` forms the hypergraph on the finite subtype
Z by restricting actual edges contained in Z. Its image under the
subtype embedding is exactly the original edges lying in Z. Uniformity
and star-freeness descend. For a missing triple in the subtype, its
embedded triple is missing from E. Saturation of E gives a new six-star
witness; it must use the inserted triple, so its center lies in Z.
Isolation ensures every original edge incident to this center is in Z.
The inserted triple is in Z too. Hence every leaf and edge of the
witness lies in Z, and pulling back along the subtype gives a literal
six-star witness in the restriction. This proves saturation on Z,
including when Z is empty or tiny. No assertion of arbitrary induced
subgraph saturation is used: isolation is essential.

Every incident edge at a retained vertex is retained, so its degree is
unchanged. Removed vertices all had degree ten and contributed zero
defect. Consequently the residual has the same D. By (3) and the
degree-sum identity, writing n0=|Z| and m0 for its edge count,

    n0 <= D,   n=n0+6c,   m=m0+20c,   D+3m0=10n0.

Relabel the retained vertex type as Fin n0 by an actual equivalence.
This gives an actual realization at (n0,m0). Conversely, every such
realization pads by c complete six-blocks to a saturated system at
(n,m), by the arbitrary-order padding theorem. Thus the exact new
Lean theorem `arbitrary_defect_reduction` states, for D+3m=10n,

    ArbitraryRealized n m iff there exist n0,m0,c with
      ArbitraryRealized n0 m0,
      n0<=D, n=n0+6c, m=m0+20c, D+3m0=10n0.             (4)

In particular at a fixed defect and a fixed residue of n modulo six,
the possible orders are either empty or all orders in that residue
starting at a least realized order at most D. This follows from (4)
and complete-six padding, and gives a finite seed condition without
assuming isolated decomposition for arbitrary degree-ten vertices.

### One explicit finite closure bound

The upper end of (2) is 20q+ell_r-291. If a candidate size is above
this interval and respects the degree-ten upper bound, then

    D=10n-3m <= 870+10r-3ell_r <= 905.

The six values of the middle expression are respectively
882, 886, 890, 897, 901, 905. By (4), every such candidate reduces to
a saturated residual on at most 905 vertices of the same residue
modulo six and with the same degree defect; conversely every such
residual that pads to the desired order certifies the candidate.
Orders below 180 are already a finite problem. Thus the entire
arbitrary-order spectrum reduces to a finite collection of literal
realizability questions on orders at most 905, together with the
analytic bulk coverage. For every n>905 the bulk is unconditional,
and the remaining high-end question is the existence of one seed for
each admissible defect/residue pair, on order at most that defect.
The previously known exact spectrum for multiples of six can of course
replace the corresponding part of this finite problem. The bound 905
is not a claim that exhaustive enumeration to that order is practical,
nor that those residual spectra have already been determined. In
particular this reduction does not prove the remaining nonmultiple-six
upper exclusions or assert complete resolution of the general spectrum.

## 7. Formal verification and scope

New module: `formalizacion/CampaignII/BergeArbitraryOrderReduction.lean`.
It imports the frozen `BergeEightDeficit`, `BergeCompletePadding`, and
`BergeSparsePadding` modules. The fifteen explicit theorem reports
cover the arbitrary lower bound, arbitrary padding, isolated high
components, the crossing neighborhood disjointness and residual bound,
the literal isolated restriction (map, saturation, degree), preserved
defect, realized residual, and exact reduction (4).

The final individual compile used the pinned Lean 4.19.0 cache,
CPU4 affinity, one Lean thread, timeout 75s. Attempt 01 exposed the
namespace of the sparse padding seed. Subsequent attempts refined the
new subtype-sum and arithmetic proof and removed an unused-section
variable warning; attempt 04 had only a doc-comment placement error.
Attempt 05 exits 0 with fifteen reports containing only
`propext`, `Classical.choice`, and `Quot.sound`, with the exact
`arbitrary_defect_reduction` signature printed. No old module, root
import, or Mathlib cache was edited or rebuilt. The proof of the
residue gadget and switching construction, and the arithmetic
combination yielding the global bound 905, are conventional and
not asserted to have individual Lean declarations here. Independent
review and aggregate integration remain separate validation steps.
