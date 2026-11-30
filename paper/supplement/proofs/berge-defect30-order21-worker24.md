# Short independent exclusion of the order-21 residual at total defect 30

30 November 2026, worker 24 (Corte 10). Conventional proof using the previously established local degree and shadow theorems. No builds, witness enumeration, or new negative computer certificate. Worker 6 owns the order-9 and order-15 cases; neither is asserted solved here. The order-21 exclusion is already a consequence of worker 6's broader conventional residual bound through defect 30, but the following argument is independent of that larger irregular degree-nine analysis.

## Statement and reduction

Let H be a finite simple three-uniform Berge-K_{1,6}-saturated hypergraph, and use the **total degree defect** D=10n−3m=Σ_v(10−degree(v)), where n is the vertex count and m the edge count. Delete all isolated complete six-vertex components, leaving the saturated residual F on R vertices. Thus D is unchanged, n=R+6c, and m=|E(F)|+20c for an integer c≥0. In this note a residual means this fully stripped system, not an arbitrary realization on the same number of vertices.

**Theorem.** There is no fully stripped residual of order 21 and defect 30. More strongly, every such order-21 residual has D≥33. Consequently, for defect 30 in order residue 3 modulo 6, the previously certified sharp residual reduction leaves only the orders 9 and 15 to decide: their edge counts must be 20 and 40 respectively. In particular the order-21, 60-edge case cannot occur as a new stripped residual. This does not yet exclude a realization on 21 vertices obtained by padding one of the smaller possible residuals.

First, all degrees are at most ten. Write h for the number of degree-ten vertices in F. The established sharp residual inequality is

    7R+43h ≤ 5D.

It applies to the stripped residual because an isolated degree-ten closed six-neighborhood would be a complete six-component and has already been removed. For R=21 and D≤30 it gives 147+43h≤150, so h=0. Thus all residual degrees are at most nine. For an order-21 residual, D is divisible by three; 7R≤5D implies D≥30 by this congruence. It suffices to rule out D=30 (the argument below also works under D≤30 without using this last observation).

## Forced degree and wide-neighbor profile

Let Y,W,L,K,J denote the vertices of degree nine, at most eight, at most seven, at most six, and at most five, respectively, and let y,w,l,k,j be their cardinalities. Under the degree-nine cap, Y and W partition the residual and J⊆K⊆L⊆W. Counting the first five threshold contributions to the defect gives

    y+w=21,     w+l+k+j ≤ D−21 ≤9.                       (1)

Call a vertex wide when it has at least six shadow neighbors. Every degree-nine vertex has a wide neighbor; each wide vertex has degree at most seven. Each degree-nine neighbor of a given low vertex contributes at least three to its codegree sum, which is twice its degree and hence at most fourteen. Thus one wide vertex can see at most four degree-nine vertices. Counting the incidences, without assuming unique coverage, gives

    y ≤ 4 * (# wide vertices) ≤ 4l.                      (2)

From w≥l and (1), l≤4. From w≤9−l, y≥12+l; then (2) gives 12+l≤4l, so l≥4. Hence equality is forced throughout:

    l=4,   w=5,   y=16,   k=j=0.

The residual consists of sixteen degree-nine vertices, one degree-eight vertex, and four degree-seven vertices. Moreover the sixteen degree-nine vertices must be covered by all four low vertices, each of which must be wide and have exactly four degree-nine neighbors. No low vertex can be narrow or cover fewer than four: either would make the union of these covering neighborhoods have cardinality at most fifteen. In particular these covering four-sets are pairwise disjoint.

## First contradiction: the all-low triple count

At every wide degree-seven vertex v, the established exact link classification is K4 disjoint union K2 on a six-element shadow. This can also be seen from the incidence-rank formula: the rank of a tree component is its edge count and the rank of a cyclic component is its vertex count. Since the link has seven edges, rank at most five and support at least six, it must have a cyclic component on four vertices and a separate single tree edge, and equality forces the cyclic component to be K4. A cyclic component on three vertices would supply at most three edges and the remaining rank at most two could supply at most two additional edges. A larger cyclic component, or two cyclic components, would leave no rank for the tree component required by the wide support.

The two endpoints of K2 have codegree one with v. No vertex of degree at least eight has codegree one with any shadow neighbor, by the high-degree local link classification. The K2 endpoints are therefore low vertices of degree seven. The four degree-nine neighbors of v must be exactly the K4 vertices: neither K2 endpoint has high degree, and there are exactly four other neighbors. The six triples arising from K4 thus all have their other two vertices in Y. The single triple arising from K2 has all three vertices in L. Consequently **every vertex of L lies in exactly one all-low triple**. Counting incidences between the four low vertices and the all-low triples gives

    4 = 3 * |{e∈E(F): e⊆L}|,

which is impossible. This is a direct structural contradiction, not a search over residual graphs. Notice that a triple through two low vertices and one high vertex cannot interfere with the count: at any low vertex the complete link description already enumerates all seven incident triples.

## Second contradiction: disjoint regular blocks

An independent final step, convenient for the existing Lean infrastructure, uses worker 26's `degree_nine_regular_block_strong_wide`. It applies because the maximum degree is nine and every wide vertex has degree at least six (indeed seven). Each degree-nine vertex then lies in the four-vertex core C of a regular block C∪P, with exactly two low ports P. Distinct regular blocks are disjoint unless both their cores and ports agree; this is the established `RegularNineBlock.disjoint_or_eq` property. Core vertices have degree exactly nine and ports at most seven. The sixteen degree-nine vertices must therefore lie in four disjoint blocks (each has precisely four degree-nine vertices); these blocks alone require 24 vertices, or eight distinct low ports. Both contradict the forced profile. The proof only needs three disjoint blocks to exceed the four available low ports, so either block-counting formulation is sufficient.

This alternative does not require the general irregular-degree-nine defect analysis and does not use a hypothesis of minimum degree six in the original ambient hypergraph. The forced profile supplies even the stronger minimum-degree-seven property on this particular residual. Either final contradiction establishes the theorem.

## Exact residue-three consequence and open cases

For any realization with n≡3 (mod 6), D=30, stripping leaves R≡3 (mod 6), R≤floor(5D/7)=21. The candidates are 3,9,15,21. At R=3, the arithmetic edge count (10R−D)/3 is zero; the missing unique triple can be added without creating a six-star on three vertices, so that empty system is not saturated. The order-21 case is excluded by the theorem. The remaining cases are precisely

    (R,m0)=(9,20) or (15,40).

Conversely if either of these smaller saturated seeds exists, then padding extends it to every larger order of the same residue, and defect remains 30. This is an exact disjunction reduction, **not a decision of either of the two remaining cases**. If both are excluded by worker 6, the entire residue-three defect-30 class is excluded; if either is realized, the corresponding padded orders are realized. No inference from a failed search is used.

## Dependencies and formalization scope

The independent proof uses the following previously established literal theorems (source inspected read-only):

* `berge-sharp-residual-and-composition.md`, `BergeResidualSharpBound.lean`: the fully stripped reduction and `arbitrary_residual_sharp_defect_bound`, yielding 7R+43h≤5D.
* `BergeLowDefectBand.lean`: `LowDefect.nine_belowEight_sum`, `LowDefect.threshold_budget`, `LowDefect.weighted_nine_low`, or the weaker unweighted cover estimate. Their precise cardinality premises yield (1)–(2) using natural arithmetic. The final strong-wide block theorem is `degree_nine_regular_block_strong_wide`.
* `BergeNineCodegree.lean`: `degree_seven_wide_link_structure` and its codegree profile; `degree_nine_has_wide_neighbor` and `degree_nine_codegree_ge_three`; the high-degree codegree-at-least-two property also appears in the existing small-order analysis.
* `BergeEightBlocks.lean`: `RegularNineBlock.disjoint_or_eq`, `RegularNineBlock.block_card_six`, and `RegularNineBlock.port_low` for the block-count variant.

The new proof is conventional and does not add or assume a new Lean theorem. Prime may use the second contradiction to formalize the order-21 exclusion. The first variant is useful as an independent mathematical audit of the forced profile. Worker 6's `berge-defect-thirty-structural-worker6.md`, Section 4, already derives a wider residual bound R≤16 or R=18,D=30 using a more extensive structural analysis; the present order-21 proof gives a shorter independent special case, not a claimed improvement of that wider bound. No external priority claim, new compilation, search, or historical source edit was made.
