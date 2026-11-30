# Two targeted arbitrary-order obstructions: residue two at defect 23 and residue three at defect 24

**Status.** Conventional proof using the already certified structural lemmas and a small exact finite computation. The only computational cases are the six fixed high-link block cases on eight and nine vertices. Two independently implemented exact rank oracles and different branching orders give the same negative result. No broad random witness search. At the coordinator's additional request, the generic local obstruction checker and one actual subtree were subsequently individually kernel-certified; the six complete root checks and the analytic assembly have not been newly kernel-certified. See Section 6.

## 1. Statement and reduction to four small orders

Let E be a saturated simple 3-uniform Berge-K_{1,6}-free hypergraph, n its order, m its edge count, and D=10n-3m its total degree defect. We prove:

* D=23 and n congruent to 2 modulo 6 are impossible;
* D=24 and n congruent to 3 modulo 6 are impossible.

Use the established literal `arbitrary_defect_reduction_sharp` in `BergeResidualSharpBound.lean`. It supplies a saturated residual with order n0, size m0, the same D and residue modulo six, and 7n0<=5D. For D=23 and residue two, n0 is one of 2,8,14. Order two is impossible because D+3m0=20 has no nonnegative solution. Orders eight and fourteen require respectively 19 and 39 edges. For D=24 and residue three, n0 is one of 3,9,15. Order three would require two edges, but has only one triple. Orders nine and fifteen require respectively 22 and 42 edges. Thus only these four pairs matter.

Throughout, the degree cap ten and identity D=sum_v(10-deg(v)) are the already certified incidence bounds. A degree-eight, nine or ten vertex has exactly five shadow neighbors; a degree-nine vertex has link K5 with one pair deleted. A high vertex means degree at least eight. A wide vertex has at least six shadow neighbors and therefore degree at most seven.

## 2. Excluding degree-ten centers at the two smaller orders

Suppose n=8,m=19 or n=9,m=22. If a degree-ten vertex has an isolated closed shadow neighborhood P, P is a complete six-block. Its complement is isolated and of size at most three, so saturation forces every triple in that complement. The edge count is therefore 20+choose(n-6,3), equal to 20 or 21 respectively, neither target. This is also exactly the existing `small_isolated_ten_edges` theorem.

If a degree-ten vertex v has a nonisolated closed neighborhood, use `small_crossing_ten_other_low` and `small_crossing_ten_defect` from `BergeSmallOrderConstraints.lean`: at orders at most eleven all vertices other than v have degree at most seven, and a crossing costs at least 3n-1 units of total defect. Consequently n=9,D=24 is impossible, since 3n-1=26.

For n=8,D=23, equality must hold in that lower bound. In detail, choose a crossing neighbor a of v, which has degree at most five by the crossing-neighbor theorem. The other six vertices have degree at most seven. Thus the degree sum is at most 10+5+6*7=57, exactly 3m. Equality forces v of degree ten, a of degree five, and all six others of degree seven. In particular a is the unique crossing neighbor of v: any other crossing neighbor would also have degree at most five.

Write P for the six-vertex closed neighborhood of v, and x,y for its two exterior vertices. The unique crossing edge at a exists, and `crossing_exact_incident` identifies all incident edges of a as its four internal spokes and that single edge. It cannot contain any other vertex of P, since that vertex would be a second crossing neighbor (and v itself has no exterior neighbor). Hence the crossing triple is {a,x,y}. Any edge through x either is entirely outside P, which is impossible with only two exterior vertices, or crosses through a vertex of P. That vertex must be a and the edge must be the unique crossing triple. Therefore deg(x)=1, contradicting deg(x)=7. This excludes the last degree-ten case.

## 3. The larger residual orders: purely structural exclusion

Consider (n,m,D)=(14,39,23) or (15,42,24). If an isolated complete six-block exists, delete it. The remainder is isolated and saturated (by `isolatedRestriction_saturated`), and its edge count is reduced by 20. This descends to one of the small cases of Section 2 and Section 4. Otherwise no isolated degree-ten vertex exists, so every degree-ten vertex would belong to H_cross and Z=V in the existing structural estimate

    7|Z|+43|H_cross| <= 5D.

For n=14,D=23, 98+43>115. For n=15,D=24, 105+43>120. Hence the degree cap is nine in both cases.

### 3.1 Refined wide-neighbor budget

Let y,w,l,k,j count vertices of degree exactly nine, at most eight, at most seven, at most six, and at most five respectively. Since all degrees are at most nine,

    y+w=n,    j<=k<=l<=w,
    w+l+k+j <= D-n = 9.                                  (A)

The last inequality follows by charging each vertex one base unit of defect, then one unit for each of the four nested thresholds. A vertex of degree less than five may cost still more, which does not weaken (A).

Every degree-nine vertex has a wide neighbor, by `degree_nine_has_wide_neighbor`. Every such neighbor has degree at most seven. The existing `low_degree_nine_neighbor_bound` bounds its number of degree-nine neighbors by four. If its degree is at most five, the stronger `weak_wide_nine_neighbor_bound` bounds that number by two: with at least six shadow neighbors, each consuming one codegree incidence, and each degree-nine neighbor consuming at least two further incidences, at most two fit within the total codegree sum 2deg(v)<=10. Counting only wide witnesses, a narrow low vertex contributes zero and hence satisfies the same capacity bound. Thus the union of all these possible wide witnesses covers the degree-nine set and

    y <= 4(l-j)+2j = 4l-2j.                               (B)

In particular if j>=1, (A) implies w<=9-l-2j and 2l+2j<=9, while (B) implies

    n-9+l+2j <= 4l-2j,
    3l >= n-9+4j.                                        (C)

For n=15, j>=1 would give l+j<=4 but 3l>=6+4j. Already at j=1 this requires l>=4 and l<=3, and increasing j strengthens both contradictions. Thus j=0.

For n=14 and j>=1, (C) yields 3l>=5+4j. Again j>=2 contradicts l+j<=4. Therefore j=1 and l=3. Then w<=4, while y=14-w<=4*3-2=10 forces w>=4. Consequently w=4, y=10, and (A) forces k=1. All nine available extra defect units are exhausted. The exact profile is ten degree-nine vertices, one degree-eight vertex, two degree-seven vertices, and one degree-five vertex; no degree-six or lower-than-five vertex remains possible.

Equality in (B) now forces both degree-seven vertices and the degree-five vertex to be wide. Each of the former sees exactly four degree-nine vertices, and the latter sees exactly two. Choose one degree-seven vertex b. Its wide link is a complete four-vertex core link and one disjoint exceptional pair (`degree_seven_wide_link_structure`, or `wide_link_six_seven`). The exceptional pair has codegree one at b, so each of its vertices has degree at most seven (`codegree_one_neighbor_low`). There are exactly three such low vertices including b, so the pair consists of the other degree-seven vertex c and the degree-five vertex a. Hence {a,b,c} is an actual edge.

But a has two degree-nine neighbors u,v. Each of codegree(a,u),codegree(a,v) is at least three by `degree_nine_codegree_ge_three`. Their sum must therefore be at least six. The edge {a,b,c} contributes zero to this sum. There are only four other edges incident to a, and at most one of those can contain both u and v (it must equal the triple {a,u,v}). They contribute at most five incidences in total, contradiction. This eliminates j>=1 at order fourteen as well.

### 3.2 All degrees at least six: disjoint regular blocks

It remains that all degrees are between six and nine inclusive. Since D<2n, some vertex has degree nine. The newly established minimum-degree version `degree_nine_regular_block_min_six` supplies a regular block C union P: four degree-nine core vertices, two ports of degree six or seven, and at least one wide port. Each core's closed shadow neighborhood is precisely this six-set. All four core triples and all twelve triples consisting of one port and two core vertices occur, giving sixteen internal edges. A port has exactly those six internal edges, and at most one extra edge, disjoint from the core. These facts follow from `RegularNineBlock` and `RegularCorePort` in `BergeEightDeficit` and `BergeEightBlocks`.

The block costs at least ten units of defect by `RegularNineBlock.defect_bounds`. If every degree-nine vertex lies in this first block, all n-6 exterior vertices have degree at most eight and therefore contribute at least 2(n-6) further units. Thus D>=10+2(n-6), equal to 26 or 28 at the two orders, contradicting 23 or 24.

Otherwise another degree-nine vertex lies outside this block. Its regular block must be disjoint from the first by `RegularNineBlock.disjoint_or_eq`. There remain exactly two or three vertices outside the two six-blocks. Let x be any such vertex. No incident edge of x can meet a core vertex, because all core neighborhoods are locked inside their respective blocks. Hence every incident edge of x either lies wholly in the remainder (at most choose(2,2)=1 possibility) or meets one of the four ports. Each port has at most one extra incident edge outside its core-based internal link. Consequently x has at most four port-touching edges and at most one entirely exterior edge, hence degree at most five. This contradicts the assumed minimum degree six. Both larger cases are thereby excluded without a finite graph search.

## 4. Exact finite high-centered block computation at orders 8 and 9

By Section 2, any saturated target has maximum degree eight or nine. Indeed 3m>7n (57>56 and 66>63 respectively), so degree at least eight is attained. Choose a maximum-degree vertex and relabel it 0. It has precisely five neighbors, which we label 1,...,5. Relabel the remaining exterior vertices arbitrarily.

The link of 0 is the complete graph on labels 1,...,5 with exactly one missing pair if the maximum degree is nine, and exactly two missing pairs if it is eight. Up to relabeling the five neighbors, the three possibilities are precisely

    cap 9: missing {(1,2)};
    cap 8: missing {(1,2),(1,3)};
    cap 8: missing {(1,2),(3,4)}.

The last two cases distinguish whether the two deleted pairs share a vertex. These are all possible local high-block types, not samples. In each case fix every spoke {0,a,b} corresponding to an undeleted link pair and forbid all other edges through 0. Every remaining possible edge is a triple of the n-1 labels different from 0. Thus there are only 35 or 56 optional triples, respectively. The following exact branch-and-bound procedure asks if this fixed block admits a star-free extension of the target size subject to maximum degree equal to the cap. Saturation is not even needed for this obstruction.

### 4.1 Exact rank oracle by ordinary link components

For a vertex v, its link graph has an edge {a,b} for each triple {v,a,b}. A Berge star centered at v is precisely a matching from distinct link edges to distinct incident vertices. In each nonempty connected component of the link graph with s vertices and t edges, this matching number is min(s,t). To see this, a tree has t=s-1 and all its edges can be matched to their child vertices after choosing a root. A connected graph containing a cycle has t>=s: choose one cycle, orient it cyclically, and attach a spanning forest of trees rooted on the cycle. Assign each cycle edge to its distinct forward endpoint and every forest edge to its child. This assigns s distinct vertices to s distinct edges. Isolated vertices contribute zero. The upper bound min(s,t) is immediate from either side of the matching. Summing over components is exact.

This gives the incremental rank rule used in the first checker. Add a new link edge ab. If its endpoints belong to cyclic components (including the case of the same cyclic component), the matching number does not increase. In every other case it increases by one: two distinct tree components merge to a tree, a tree and cyclic component merge to a cyclic component, or a tree gains its first cycle. These statements also cover previously isolated vertices, which are tree components of size one. Tracking the components and a Boolean cyclic flag by union-find therefore computes the literal rank exactly. An edge of the triple system is allowed only when all three affected link ranks stay at most five and all three affected degrees stay at most the specified cap.

### 4.2 Complete branching with monotone pruning

At a node let F be the currently included triple set, A the remaining optional triples, and t=m-|F|. If t=0 a target extension exists. If |A|<t no extension is possible. Otherwise remove from A every triple that individually violates the rank-five or degree-cap condition when added to F. Such violations persist under additions, because the degree and actual matching number cannot decrease, so no valid extension was discarded. Let A' be the remaining set. If |A'|<t there is again no extension.

An additional exact necessary condition is

    sum_{v != 0} min(number of triples in A' through v, cap-deg_F(v)) >= 3t.

Every new triple avoids 0 and contributes three incidences to this sum. If this inequality fails, no target completion can exist. Otherwise choose any one triple e in A' and explore both branches, including e and excluding e. Each valid extension has exactly one of these two statuses. There is no pruning based on heuristic ranking or numerical approximations; the heuristic merely chooses the next branching triple. The optional set strictly decreases at each branch, so this finite recursion terminates. Induction on its size proves the returned Boolean existence answer is exact.

The first implementation is `experimentos/corte10/berge-two-defect-blocks-worker27.cpp`. It independently verifies any positive output by augmenting-path matching and every missing insertion; no positive candidate was reached. In the six cases the numbers of visited nodes and completed target sets were:

| n,m | Maximum degree | Missing pair type | Nodes | Target sets reached |
|---|---:|---|---:|---:|
| 8,19 | 9 | one | 283 | 0 |
| 8,19 | 8 | adjacent | 365 | 0 |
| 8,19 | 8 | disjoint | 795 | 0 |
| 9,22 | 9 | one | 1749 | 0 |
| 9,22 | 8 | adjacent | 4477 | 0 |
| 9,22 | 8 | disjoint | 8637 | 0 |

The independent implementation `experimentos/corte10/berge-two-defect-matching-worker27.py` represents each actual link as a bitmask of pairs. It computes the maximum bipartite matching by augmenting paths, not by the component-rank formula. The matching algorithm processes each left link edge, recursively reroutes the current matched edges along alternating paths, and increases cardinality exactly when an augmenting path exists. Processing every left edge in turn yields a maximum matching: inductively it is maximum on the already processed edges, so after adding one left vertex any increase is witnessed by an augmenting path beginning at that vertex. It caches only exact rank results. The branch order also differs from the C++ implementation: it selects by degree slack and compatible incident option counts, rather than the DSU rank-increment score. All other pruning follows the independently stated necessary conditions above. Its six results are:

| n,m | Maximum degree | Missing pair type | Nodes | Target sets reached |
|---|---:|---|---:|---:|
| 8,19 | 9 | one | 587 | 0 |
| 8,19 | 8 | adjacent | 627 | 0 |
| 8,19 | 8 | disjoint | 1127 | 0 |
| 9,22 | 9 | one | 2479 | 0 |
| 9,22 | 8 | adjacent | 5515 | 0 |
| 9,22 | 8 | disjoint | 9961 | 0 |

Both computations terminate normally with exit code 0, rather than a timeout or an unexplored branch. The log files are retained. In particular, the small result is stronger than failure to find a saturated graph: no star-free simple triple system of the respective target size with maximum degree at most nine exists. Graphs with degree at most seven are excluded by degree sum; graphs with larger maximum degree have been considered in Section 2 using saturation. This completes the small-order exclusions. Neither checker used random trials or looked at any other target size or order.

## 5. Conclusion and validation scope

Sections 2--4 exclude all four residual pairs, and Section 1 then excludes the two requested defect/residue combinations at every order. The structural statements, degree identities, and padding reduction invoked above are already Lean theorems. The new analytic argument in Section 3 is conventional, as is the six-case exact finite computation in Section 4; these steps are not yet represented by new kernel-checked declarations. The scripts use no external library, randomized search, or unverified historical seed. They only check the fixed high-center link types of the specified two small orders.

The retained commands used CPU4 affinity and a 75-second timeout per check:

    taskset -c 4 g++ -O3 -std=c++17 experimentos/corte10/berge-two-defect-blocks-worker27.cpp -o /tmp/berge-two-defect-blocks-worker27
    timeout 75s taskset -c 4 /tmp/berge-two-defect-blocks-worker27
    timeout 75s taskset -c 4 python3 experimentos/corte10/berge-two-defect-matching-worker27.py

Both verification outputs and exit files are in `formalizacion/verificacion/corte10/` with the respective source prefixes. No prior file, root import, or Mathlib cache was edited or rebuilt. Independent author-distinct review remains separate from this result.

## 6. Additional kernel-checked obstruction checker and bounded concrete test

The new generic module `formalizacion/CampaignII/BergeLocalBlockObstruction.lean` proves the soundness of a finite certificate whose edge universe is indexed by `Fin N`. Given a code function and injectivity of its decoded triples, represent the forced edges I and optional edges A by natural-number bit masks. An actual model is a finite set of indices F with its decoded literal edge family star-free, all degrees at most the cap, and cardinality equal to the target. The state invariant is

    maskSet(I) subseteq F subseteq maskSet(I OR A).

Each forbidden-mask rule contains an actual center and either a certified list of six distinct representative leaves and their six distinct incident triples, or a mask containing more than the cap many distinct triples all through the center. For the former, the existing `BlockNumeric.Witness.checked` proves literal validity of the six-witness. For the latter, injectivity of the decoding maps the indicated index set injectively into the actual incident edge family. Thus `rule_sound` proves that a model cannot contain the complete mask of any checked rule. The checker does not assume correctness of the external rank calculation or the external branching heuristic.

To delete an optional bit i, the certificate points to a checked rule R, and the kernel checks that R AND (I OR 2^i)=R. If i were present in F, all of R would be present in F, contradiction. Repeated deletions preserve the state invariant (`prune_sound`). A leaf checks that the total available edge count is strictly below the target. At a split on i, both the including and excluding children must check successfully. Actual membership of i in F chooses the appropriate child; the bit-mask membership identities justify both transitions. Structural induction proves `tree_sound`. Finally, `literal_block_obstruction` obtains the actual index set F as the inverse image of the original literal edge set, using injectivity of the decoder and upper inclusion into the allowed block universe. It then derives the impossibility of the original literal graph. This is an actual mathematical soundness theorem, not a postulated graph encoding.

The generic module's final individual build, CPU4, one thread, timeout 75s, Lean 4.19.0, is `berge-local-block-obstruction-worker27-02.log/.exit`, exit 0; all four printed axiom reports contain only the three permitted foundational axioms. The earlier attempt 01 records local elaboration errors that were corrected.

The new certificate generator `experimentos/corte10/berge-two-defect-tree-worker27.py` produces explicit witness rules and count-only branch certificates for all six roots in `berge-two-defect-tree-worker27.json`. The generator succeeds on CPU4 with the same 75-second bound. Unlike the two exact negative computations in Section 4, these larger trees omit the additional summed degree-capacity pruning to keep the formal checker simple. The generator output has the following node/rule counts: 769/622, 1089/967, 1829/1354 at order eight; 2939/2190, 9009/5009, 16039/4577 at order nine. These are generated certificates, not six checked root equalities.

The monolithic Lean root for order eight with maximum degree nine was emitted by `berge-two-defect-lean-worker27.py`, but its individual compilation hit timeout 75 (exit 124, log `berge-local-obstruction8type0-worker27-01.log`). Its unverified source is preserved as `experimentos/corte10/berge-local-obstruction8type0-unverified.lean`, outside CampaignII, and is not an integrated theorem. No repeat of the monolithic build was attempted.

Instead, one actual subtree of that same root, path NYYNNN (N means exclude the next split bit and Y include it), was extracted with its exact forced and allowed masks, I=68786624974 and A=36091667882704896, and its rule indices compactly remapped. Its certificate has 19 nodes and 37 distinct rules. The standalone module `formalizacion/CampaignII/BergeLocalObstructionSubtree8.lean` contains the literal sorted triple list, injectivity proof, explicit forbidden-mask rules and the tree. Its `subtree8Rules_ok` and `subtree8Tree_ok` are kernel definitional-equality checks, and `subtree8_literal_impossible` proves that no actual nineteen-edge star-free system of degree cap nine fits those particular masks. The individual build `berge-local-obstruction-subtree8-worker27-01.log/.exit` exited 0, with only the permitted foundational axioms. The extracted data and path are retained in `experimentos/corte10/berge-local-obstruction-subtree8.json`.

The subtree proves a genuine partial local exclusion, not the complete maximum-nine case, and no root-completion result should be inferred from it. The all-order exclusions of D23/r2 and D24/r3 in Sections 1--5 remain conventional conclusions using exact independent computational evidence for the six roots. To complete full Lean certification, the remaining tasks are chunked assembly of all root certificates, formal relabeling into the three fixed local block types, and formalization of the analytic case reduction not already supplied by existing modules. These are precise scope limitations; no new build or search is performed beyond the bounded attempts reported here.
