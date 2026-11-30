# Corte10: exact exclusions at total defect 30 (residue 3) and 25 (residue 4)

30 November 2026. Worker 6. This note closes the four assigned residual cases. The cases on 15 and 16 vertices have symbolic conventional proofs; those on 9 and 10 vertices use a small, exhaustive finite link-case enumeration with a correctness proof, using only Python integers. The latter is not presented as a purely handwritten proof or a Lean theorem. No random search, external solver, or build. Worker27's assigned defects 23 and 24 are not addressed here.

Write D=10n−3m for total degree defect. Use the preceding structural proof `pruebas/berge-defect-thirty-structural-worker6.md`. Its residual is obtained by deleting all isolated complete six-vertex blocks. Defect is unchanged, and residual order r is congruent to ambient order modulo six. For D<=30, the crossing-degree-ten classification there shows that any remaining degree-ten vertex requires D=27 and r=12. Otherwise every residual degree is at most nine, r<=16 except for the r=18,D=30 regular endpoint, and every nonregular degree-nine vertex costs D>=r+13. Here a regular six-block has four locked degree-nine core vertices and two ports, each having K4 on the core as its link, possibly with a disjoint exterior K2; at least one port is wide. The block defect is 10 or 11. Distinct regular blocks are disjoint. Outside degree-at-least-eight vertices cannot be adjacent to a regular block, because all core shadows are locked and all exterior port codegrees are one.

The goal is to exclude:

    D=30, r=9,m=20 or r=15,m=40;
    D=25, r=10,m=25 or r=16,m=45.

There is no degree-ten vertex in any of these four residuals.

## 1. Sharpening the irregular-nine budget when D-r=15

This section applies to both (r,D)=(10,25) and (15,30). All vertices have degree<=9. Thus D−r is the sum of excess defects 9−degree(v), one for a degree-eight vertex, two for a degree-seven vertex, three for degree six, and at least four for degree at most five.

Suppose v has degree nine but does not belong to a regular block. Let P be its closed six-vertex shadow neighborhood. We revisit the exhaustive local case analysis in Section 2 of the preceding proof. The following costs and information about P use only that analysis:

| Irregular case | Minimum excess defect | Low vertices in witness | Weak vertices (degree <=5) |
|---|---:|---:|---|
| Wide codegree-four neighbor | 14 | 6 | at least one, in P |
| Strong wide port and weak wide port | 14 | 6 | at least one, in P |
| Two weak wide ports | 14 | 5 | at least two, in P |
| Weak wide port, narrow other port, no triple through both ports and a core vertex | 17 | 7 | at least one, in P |
| Weak wide port, narrow other port, one triple through both ports and a core vertex | 15 | 6 | one, in P; also one degree-eight core leaf |

The first three rows are exactly the previous excess-defect bounds: six low vertices with one weak vertex cost 6*2+2=14; five low vertices with two weak vertices cost 5*2+4=14. For the fourth row the earlier bound counted only the five low vertices in P: weak p of degree five, narrow q of degree six, and three core leaves of degree seven. Their excess defect is 4+3+3*2=13. The component of p's link on the core is the three-edge star; the remainder is a rank-two forest on exterior vertices. This forest has at least two distinct leaves, each of which has codegree one to p, and hence degree at most seven. Both are outside P: no triple through both ports and a core vertex is present, q has no exterior neighbor, and the core is locked. They add at least four excess units, yielding 17. For the last row, the degrees in P are nine, eight, seven, seven, seven, five, and the two distinct exterior endpoints of the weak port's crossing triple have degree at most seven. Hence the excess cost is 0+1+3*2+4+2*2=15.

With D−r=15 the fourth row is impossible. In all other rows there is no weak vertex outside P: the mandatory low/weak counts use at least fourteen excess units (fifteen in the final row), leaving at most one more. More precisely there are at most six low vertices and at most one degree-eight vertex. In the first two cases all five vertices of P other than v are low. This is also true in the two-weak case; in the last case there are four lows and one degree-eight vertex besides v. Thus v is the only degree-nine vertex in P, and the total number of degree-nine vertices is at least r−7.

Any degree-nine vertex outside P has no weak wide neighbor. To see this, all weak vertices are in P, and each has at most two incident triples meeting the exterior. In the wide-codegree-four case the weak vertex has four internal spokes and just one crossing triple. In the strong/weak or both-weak port cases a weak port has at least three internal spokes and degree at most five. The final weak/narrow case has only one crossing triple at its weak port. Therefore the codegree from an exterior vertex to a weak vertex in P is at most two. A degree-nine vertex has every positive codegree at least three, so cannot be adjacent to any of these weak vertices. By the local strong-port conclusion of the preceding proof, every such exterior nine-vertex is regular.

Furthermore, any regular block containing an exterior nine-vertex is disjoint from P. Its core cannot contain v because v is irregular, nor any other point of P because no other point of P has degree nine. Its ports cannot include v because ports have degree six or seven. For any other point u of P, the codegree of u with v is at least three. But a regular port whose core excludes v can only have exterior codegree at most one to v. Thus no point of P can be a port either.

This proves the following useful exact conclusion:

    if D-r=15 and v is irregular of degree nine,
    there are at least r−8 regular degree-nine vertices outside P,
    all belonging to pairwise disjoint six-blocks contained in V\P.   (A)

No assumption that all nine-vertices are regular was used to derive (A).

## 2. Symbolic exclusion of (r,m)=(15,40), D=30

If any nine-vertex is irregular, (A) gives at least seven regular nine-vertices in the nine-vertex complement of P. Each regular block contains exactly four degree-nine vertices, so at least two disjoint regular blocks would be required there. This is impossible. Therefore all nine-vertices are regular.

Let b be the number of regular blocks. Since r=15, b<=2. If b=0, every degree is at most eight. The defect D=30 is exactly the baseline 2r, so every degree equals eight and every shadow degree equals five. This is impossible on odd order by the handshake identity.

If b=2, three vertices remain outside the blocks. Every regular core has locked shadow; each used port has at most one exterior triple. Hence the sum of degrees of the three remaining vertices is at most

    3 choose(3,3) + 2*4 = 11.

The first term counts internal triples of these three vertices; the second counts at most four port triples, each using at most two remaining vertices. Their total defect is at least 30−11=19, while the blocks contribute at least 20, contrary to D=30.

It remains b=1. Let Q be the other nine vertices. Every vertex of Q has degree at most eight, and its total defect is either 19 or 20 depending on whether the block has defect 11 or 10. Consequently Q has at most two low vertices, all of degree at least six. A vertex of Q that is adjacent to a block port must be low by the exterior-codegree-one condition.

A vertex x of Q cannot be incident to two distinct exterior port triples: they use distinct ports (each port has at most one exterior triple), so in the link at x these two edges admit two distinct representatives outside Q. The link restricted to Q would then have incidence rank at most three and hence at most three edges. There are no other triples at x crossing into the block. Its total degree would be at most five, contrary to the budget.

If just one port is used (block defect 11), the other port is narrow and cannot meet an exterior triple. The used port must meet two distinct vertices in Q, both low. But the defect budget 19 allows only one low vertex. If both ports are used (block defect 10), their exterior triples must coincide: two distinct exterior triples would use four distinct low Q vertices, contrary to the bound of two. Hence the common exterior triple is {p,q,x} for the two ports and a unique vertex x in Q.

The link of x restricted to Q has rank at most four, since its one external link edge {p,q} adds a representative not in Q. Its total degree is six or seven, so the restricted link has five or six edges and must be K4 minus one edge or K4 on four vertices. Indeed a cyclic component of rank at most three together with other tree components of total rank at most four cannot have five edges; a rank-four cyclic component then occupies all remaining rank and has exactly four vertices. Thus x has precisely four neighbors inside Q.

Every other vertex of Q has exactly five neighbors inside Q. For high vertices this is the degree-eight link classification and no adjacency to the regular block. If there is a second low vertex y, it has degree seven and no adjacency to the regular block. It cannot be wide, since any wide link of rank at most five has a tree component, whose two distinct degree-one vertices would give two other low shadow neighbors, whereas the only other low in Q is x. A degree-seven narrow vertex has exactly five shadow neighbors.

Therefore the complement of the shadow graph induced on Q has degree four at x and degree three at the other eight vertices. It has (4+8*3)/2=14 edges. Choose a degree-eight vertex v of Q. It has three complement neighbors, and its five shadow neighbors all lie in Q. Delete v and its three complement neighbors in the complement graph. The degree sum of the deleted vertices is at most 13, and they contain at least three complement edges (those incident to v). Hence at most 13−3=10 complement edges are deleted. At least four remain among the five shadow neighbors of v. But the eight link edges at v require at least eight of the ten possible shadow pairs among these five neighbors, leaving at most two missing pairs. Contradiction.

All possibilities are excluded. This is a conventional symbolic exclusion of the entire 15-vertex case.

## 3. Symbolic exclusion of (r,m)=(16,45), D=25

The prior local defect inequality D>=r+13 for an irregular degree-nine vertex would require D>=29. Hence every degree-nine vertex is regular. Let b<=floor(r/6) count regular blocks. Their four cores give y=4b degree-nine vertices and their two ports require at least z=2b low vertices. As all other vertices have degree at most eight,

    D >= 2r−y+z >= 2r−2b >= 2r−2 floor(r/6)=28.

This contradicts D=25. No enumeration is used for this exclusion.

## 4. Symbolic reduction of (r,m)=(10,25), D=25, to maximum degree eight

A regular block would leave four vertices outside it. They are all low, since a degree-at-least-eight vertex cannot see the block and needs five shadow neighbors. In fact their total degree sum is at most

    3 choose(4,3)+2*2=16,

as at most two exterior port triples, each with at most two outside endpoints, are possible. Thus their defect is at least 40−16=24, and the block contributes at least ten, contradiction.

Now D−r=15. If there is any degree-nine vertex, it must be irregular (there is no regular block). Statement (A) gives at least 10−8=2 exterior regular nine-vertices, contradicting the absence of regular blocks. Hence every degree is at most eight. This establishes the only additional reduction needed for the exact finite exclusion below.

## 5. Exact finite closure of the 9- and 10-vertex cases

The small cases can be excluded by a bounded integer enumeration of local link types. In fact the computation excludes the stronger statement that a Berge-six-star-free 3-graph exists with the required number of edges and maximum degree in the indicated range, even without imposing saturation. The preceding structural reductions, which use saturation, are necessary for applying this stronger finite test to our residuals.

### Exhaustive link list

For a simple graph L, write the incidence rank as the sum over its connected nontrivial components of min(number of vertices, number of edges). This is the tree/cyclic formula already proved. If rank<=5 and L has at least six edges, it has a cyclic component of at least rank four: a forest contributes at most five edges, and a cyclic component of rank three contributes at most three edges plus at most two other tree edges. Two cyclic components cannot fit into rank five. A cyclic component of rank five therefore has five vertices and no other component. A cyclic component of rank four has four vertices and at most six edges; at most one further unit of rank is available, which can only be a disjoint single edge. Thus the complete list of links with >=6 edges consists of

    graphs supported on at most five vertices;
    K4 or K4 minus one edge, together with a disjoint K2.

For the first family we simply enumerate every subset of the ten possible edges on every five-element support, at each required size >=6; support of size four is included by adjoining an isolated vertex. Such a list is exact, because a graph supported on five vertices has rank at most five. All graphs with <=5 edges automatically have rank<=5 and are considered without any further restriction.

In the 9-vertex case the maximum hypergraph degree is at least ceil(60/9)=7 and at most nine. In the 10-vertex case the preceding reduction gives maximum degree at most eight and the sum 75 gives maximum degree at least eight. Fix a vertex of maximum degree, relabel it as 0, and relabel its link into the following complete list of canonical types (isolated link vertices are implicit):

- degree nine: K5 minus one edge;
- degree eight: K5 minus two disjoint edges or minus two incident edges;
- degree seven: K5 minus three edges whose missing-edge graph is triangle, claw, path with three edges, or a path with two edges disjoint from an edge; alternatively K4 disjoint union K2.

These are all possibilities up to permutation. For the degree-seven missing graph on five vertices, a connected three-edge component is a triangle, claw or path of length three; if disconnected, its components have sizes of edge sets 2 and 1 (the two-edge component is a path). Three independent edges require six vertices and do not fit. There is no unlisted type. We therefore have two canonical cases for (10,25), and eight for (9,20).

### Exact recursion and completeness

The saved pure-Python program `experimentos/corte10/berge-link-exclusion-worker6.py` implements the following finite proof by recursion. No floating-point operations, external optimization, or random choices occur.

1. Store each local graph as a bitmask on the unordered pairs of its vertex labels. Generate the complete list above of rank-<=5 links of degree at least six, bounded by the prescribed maximum degree. For smaller degrees use subsets of as-yet undecided pairs. Install the fixed maximum-degree link at vertex 0.
2. In every partial state each triple has one of three statuses: present, absent, or undecided. Its status is installed identically in the three vertex links. At each vertex keep its present and absent local pairs. Its high-link domain consists exactly of precomputed masks containing all present pairs and none of the absent pairs. The low-link domain consists of the present pairs together with any subset of undecided pairs of resulting total size at most five.
3. The minimum and maximum degrees l_v,u_v of these local domains are exact integers (empty domain is an immediate contradiction). If the target degree sum 3m is outside [Σ l_v,Σ u_v], no completion can have the target edge count. Any completion must also have its degree at v in the interval

       max(l_v,3m−Σ_(w≠v)u_w)
         <= deg(v) <=
       min(u_v,3m−Σ_(w≠v)l_w).

   These restrictions are necessary by addition of the other vertices' degree bounds. There is no inference of their sufficiency, and no approximation.
4. Choose an unresolved vertex (the program chooses the one with fewest candidate links). Enumerate every local link from its domain within the refined degree interval. Installing a link decides every undecided triple through that vertex and updates the three appearances in the local domains. This either gives a contradiction or recurses.
5. Each step completely resolves a previously unresolved vertex, so the recursion terminates after at most n such decisions. If there is a genuine star-free hypergraph with the fixed root link and target degree sum extending a partial state, all its local links are in the stated domains, its degree sum passes every bound, and its particular chosen vertex link is included among the branches. Induction on the number of unresolved vertices proves that a genuine completion reaches a complete leaf. Thus absence of every complete leaf proves nonexistence. No saturation condition is used as a pruning rule.

The integer bitset columns in the code implement only compatibility of the high-link list and filtering by its exact cardinalities. Low-link completions are listed using ordinary finite combinations. This is a complete finite case proof, not a failed heuristic search.

### Recorded exact table

The command on the actual project workspace was

    timeout 45s python3 experimentos/corte10/berge-link-exclusion-worker6.py

with log and exit record `experimentos/corte10/berge-link-exclusion-worker6.log` and `.exit`. Host session 61116 exited 0. The table records the visited nodes (including pruned nodes) of the saved simple recursion without unit propagation:

| n | m | Maximum degree | Root link type | Visited nodes | Complete leaves |
|---:|---:|---:|---|---:|---:|
| 10 | 25 | 8 | K5 minus disjoint pair of edges | 859 | 0 |
| 10 | 25 | 8 | K5 minus incident pair of edges | 514 | 0 |
| 9 | 20 | 9 | K5 minus one edge | 2691 | 0 |
| 9 | 20 | 8 | K5 minus disjoint pair of edges | 2778 | 0 |
| 9 | 20 | 8 | K5 minus incident pair of edges | 1765 | 0 |
| 9 | 20 | 7 | Missing triangle | 211 | 0 |
| 9 | 20 | 7 | Missing claw | 817 | 0 |
| 9 | 20 | 7 | Missing three-edge path | 433 | 0 |
| 9 | 20 | 7 | Missing two-edge path and disjoint edge | 1936 | 0 |
| 9 | 20 | 7 | K4 disjoint union K2 | 2963 | 0 |

Total 14967 visited states; zero complete leaves. A separate earlier recursion in an isolated analysis runtime with compatible-link unit propagation returned no witnesses for the same ten root cases. The saved simpler checker and its exact log are the reproducible evidence; the preliminary recursion is not required as a premise. No new Lean certification or external proof checker is claimed. A computer-free proof of these two local exclusions is still not supplied.

## 6. Final all-order consequence and exact scope

For D=30 at ambient residue three modulo six, the residual possibilities are r=3,9,15 under the previously established residual bound. Order three is complete by saturation and has D=27, not 30. Sections 2 and 5 exclude 15 and 9. Thus **D=30, n≡3 (mod 6) is impossible**.

For D=25 at ambient residue four modulo six, the possibilities are r=4,10,16. The complete residual on four vertices has D=28, not 25. Sections 3–5 exclude 16 and 10. Thus **D=25, n≡4 (mod 6) is impossible**.

The conclusions apply to arbitrary ambient order, not merely the four small orders, through the residual reduction. No assertion is made about other unresolved defects or the entirety of D<=30. The symbolic arguments are conventional and the two finite cases are exact computational case proofs with an explicit exhaustive recursion, not kernel theorems. No builds or random searches were performed; only the assigned cases were pursued. No priority claim.

