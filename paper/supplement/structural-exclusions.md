# Supplement A. Complete structural exclusions of edge deficits 1–6 and 8

A simple three-uniform hypergraph is a set of triples on a finite vertex set. A Berge six-star consists of a center and six distinct other vertices assigned six distinct incident triples. Saturation means freedom from such stars and creation of a star after every missing triple insertion. The shadow joins vertices contained in a common triple; the link at v consists of the pairs obtained by removing v from its incident triples. Narrow means at most five shadow neighbors; wide means at least six. At order 6q and size m, let D=60q−3m be total degree defect and d=20q−m the edge deficit. The target is to prove D=0 whenever D≤18, and to exclude D=24.

## Structural preliminaries for the negative direction
### Link-rank counting and the local high-degree classification

For any finite simple graph G with no isolated vertices, consider matchings between its edges and their incident vertices. Each connected tree on v vertices admits v-1 representatives by rooting the tree and assigning each nonroot vertex to its parent edge; it cannot admit more because there are only v-1 edges. A connected graph with a cycle admits v representatives: choose a cycle, assign its edges cyclically to its vertices, and attach each remaining vertex by a rooted spanning forest to the cycle. Its rank cannot exceed v. The rank of a disjoint union is additive, by disjointness of both sides of the incidence matching.

In the link of any vertex of a Berge-six-star-free triple system the rank is at most five. A cyclic component of rank r has at most binom(r,2) edges; a tree component has exactly its rank many edges. Two cyclic components cannot coexist because each requires rank at least three. If no cyclic component occurs, degree is at most five. If the unique cyclic component has rank three, degree is at most 3+2=5; if rank four, at most 6+1=7. Therefore degree at least eight forces a single cyclic component on five vertices, with no other component, and degree at most ten. For degrees ten, nine, eight the links are exactly K5, K5 minus one edge, and K5 minus two edges. In particular all positive codegrees at these vertices are at least two, and at degree nine exactly three neighbors have codegree four and two have codegree three.

If the triple system is saturated, any missing triple whose three centers each already have the other two vertices as shadow neighbors, and whose three shadow degrees are at most five, cannot create a six-star. Hence every shadow triangle on such narrow vertices is an actual triple. A degree-ten vertex whose five neighbors are all narrow and have their shadow contained in its closed neighborhood belongs to an isolated complete six-set: each of the five neighbors already sees the other four neighbors and the degree-ten vertex via its ten triples; no external incidence is possible, and saturation forces every internal triple.

A further local consequence is that every degree-nine vertex has a wide neighbor. If all its neighbors were narrow, the three codegree-four neighbors would already see the entire closed six-set. The two remaining neighbors see the center and those three vertices, so have at most one more neighbor each. The triple consisting of the two ports and the center is missing by the absent edge in the link K5 minus one edge, whether or not the ports are shadow-adjacent. At each of the two ports insertion can add at most one new neighbor, and each port currently has four internal neighbors. This observation alone does NOT rule out a sixth neighbor if a port already has an exterior neighbor; however such an exterior incidence is impossible: an edge using an exterior vertex and any of the four locked vertices contradicts their closed neighborhoods, while an edge with two exterior vertices gives six neighbors, and an edge using the other port and one exterior vertex also gives six. Thus neither port has an exterior neighbor. Every center in the closed six-set has at most five possible leaves after insertion, contradicting saturation of the missing triple at the degree-nine center. This proves the assertion without assuming that the ports are adjacent.

These local facts feed the existing residual and defect-budget proofs. They do not alone establish the global exclusions of deficits six and eight.

## Exclusion of deficits one through six
### Excluding positive deficits at most six

This proof uses the link-rank classification established above. Let H be saturated on 6q vertices and write D=sum_v(10-deg(v))=60q-3|E|. Suppose D<=18.

## Isolation of maximal-degree vertices

If v has degree ten, its closed shadow P has six vertices and every triple containing v in P is present. Suppose a neighbor a has an incident triple containing an exterior vertex. The link of a contains a four-edge star on the five vertices P minus a (center v), and an additional edge with an exterior endpoint. The four-star component, if cyclic, must have rank at least five; if the exterior endpoint belongs to it, rank is at least six, and otherwise the exterior edge consumes another unit of rank. More precisely a cyclic component containing the four-star and no exterior endpoint already uses five units, and the exterior incidence either enlarges that component or uses an additional component. Both are impossible. Thus the component containing the star is a tree. The remaining components have total rank at most one, so cannot be cyclic. The entire link is a forest, hence has at most five edges. Its four spokes and a single crossing edge exhaust those five. In particular a has defect five, and each exterior endpoint of that crossing edge has codegree one to a, so has degree at most seven.

Every other neighbor b of v either crosses (and likewise has degree five), or is confined to P. In the latter case at least three of its ten possible incident triples in P are absent: those containing a,b and one of the three remaining vertices other than v. They would violate the established exact incident family at a. Thus b has degree at most seven. Consequently the defect of P is at least 5+4*3=17. A distinct exterior vertex of the crossing triple has defect at least three, giving D>=20. Contradiction.

Therefore all degree-ten neighborhoods are isolated complete six-sets. Two such sets coincide or are disjoint because a shared vertex belongs to the same isolated complete set and has the same closed shadow. Delete all these sets. The residual Z is isolated, has cardinality r divisible by six, and has the same total defect D. No nonempty isolated six-set can remain: inserting a missing internal triple there could create no star because every potential center has only five possible leaves. Hence such a set would be complete, contradicting the definition of Z.

## Budget and parity

Within Z let Y consist of degree-nine vertices, X degree-eight vertices, and W degree-at-most-seven vertices, with cardinalities y,x,z respectively. Let U be the wide vertices (shadow size at least six). The link classification puts U inside W. Every degree-nine vertex has a wide neighbor, by the local lemma established above; isolation puts this neighbor inside Z. A low vertex has at most four degree-nine neighbors, since each such neighbor has codegree at least three and the sum of codegrees is twice its degree, at most fourteen. Therefore y<=4|U|<=4z.

The exact degree sum gives D>=r+x+2z; equality can hold only when all low degrees are seven. Since r<=18 and is divisible by six, r is 0,6,12 or 18. The case 6 was excluded. If r=18, the inequality forces x=z=0, contradicting y<=4z. For r=12 we have x+2z<=6 and y=12-x-z>=6+z. Hence 6+z<=4z and z<=3, so z is 2 or 3.
* If z=2, y<=8 and y>=8, hence y=8,x=2,D=18, U=W and all low degrees are seven.
* If z=3, x=0,y=9,D=18, U=W (two wide vertices could cover only eight degree-nine vertices), and all low degrees are seven.

A wide degree-seven vertex has link K4 disjoint union K2. Indeed its rank is at most five; a rank-five cyclic component would fill all its support and contradict wideness. A rank-four cyclic component with six edges plus a rank-one tree is the only way to reach seven edges. The endpoints of K2 have codegree one and must both be low, and no codegree four occurs at the wide vertex. In the first case each low vertex would need two distinct other low neighbors, although there is only one. In the second case each degree-nine vertex has exactly three codegree-four neighbors and all must be in Y, because all low vertices are wide degree seven. The symmetric codegree-four relation is a simple graph on nine vertices of degree three; its degree sum 27 contradicts the handshake identity.

Hence r=0, D=0, and |E|=20q. This proves every exclusion 1 through 6, including the small orders, without an asymptotic premise. The corresponding certified declaration is CampaignII.Berge.first_six_deficits_zero. No witness enumeration or additional Lean check is required for this conventional reconstruction.

## Exclusion of deficit eight

The following proof assumes only saturation, three-uniformity, simplicity, order divisible by six, and the preceding link-rank facts. In the twelve-vertex case let F be the residual hypergraph; Z denotes the set of its vertices of degree at most seven.

Suppose D=24. Delete the isolated complete six-sets. This preserves saturation on the residual because inserting a triple inside it cannot create a star centered in a removed component. The residual size is a multiple of six, and its defect remains 24.

If a degree-ten vertex v remains, its closed shadow P has six vertices. At least one neighbor crosses outside P (otherwise saturation fills P). The crossing-link argument above gives local defect at least 17, and shows that every crossing neighbor has exactly four spokes through v and one crossing triple. If k neighbors cross, the defect in P is at least 5k+(5-k)(6-binomial(4-k,2)), with the binomial taken as zero for arguments below two. This is because a noncrossing neighbor has four triples through v and at most binomial(4-k,2) further triples avoiding all crossing neighbors. For k=2,3,4,5 these lower bounds are 25,27,26,25, impossible. Thus exactly one neighbor crosses, and its crossing triple has two exterior endpoints.

A second degree-ten vertex cannot lie in P, since all five neighbors have degree at most seven. If it lies outside P, its closed shadow Q is disjoint from P: any shared vertex a would have to see the second degree-ten vertex outside P. Only the unique crossing neighbor of v can do so; its single exterior triple would have to contain the second degree-ten vertex, whose codegree with a would be one, contradicting the minimum codegree two at a degree-ten vertex. Thus Q is disjoint. Since no isolated complete six-set remains, Q must also cross, giving another local defect at least 17, impossible. Hence v is the only residual degree-ten vertex. The residual size is at least twelve; every residual vertex outside P has defect at least one, and at least two of them (the exterior endpoints) have defect at least three by the codegree-one condition. Therefore D>=17+6+4=27, a contradiction. This establishes isolation at D=24 directly, without assuming the residual order is twelve.

All residual degrees are now at most nine. Write Y,X,Z for degree nine, degree eight, and degree at most seven, with cardinalities y,x,z; r=y+x+z. The wide-neighbor and codegree bounds in the first-six proof give y<=4z, while D>=r+x+2z. If r>=18, then x+2z<=24-r<=6 and y>=2r-24+z>=12+z, contradicting y<=4z and z<=3. Thus r=12 (r=0 would give defect zero; r=6 would be isolated complete by saturation). In this residual the exact identity is
    y = sum_{v in Z}(8-deg(v)),    y+x+z=12.                 (1)
In particular y>=z; one degree-at-most-five vertex gives y>=z+2, and two give y>=z+4.

## 5. Structural exclusion of deficit eight: eliminating weak wide ports

The following arguments concern only the residual case in the twelve-vertex reduction above. A wide vertex of degree seven has supported link K4 disjoint union K2, and a wide vertex of degree six has link (K4-e) disjoint union K2. To check the latter as well as the former, the presence of at least six supported vertices with rank at most five forces a tree component. A forest has at most five edges; if every cyclic component has rank at most three, the total edge count is at most five. Otherwise a cyclic component of rank four exhausts all but one rank. It has four vertices and at most six edges, with exactly one possible extra rank-one component, necessarily K2. Six or seven edges force the cyclic component respectively K4-e or K4. A cyclic component of rank five would have exactly five supported vertices in total, not wide.

### 5.1. No degree-nine vertex has a wide codegree-four neighbor

Let y_0 in Y have a wide codegree-four neighbor w, and put P={y_0} union N(y_0). The four triples through y_0,w imply a four-edge star centered at y_0 in L_w on the five vertices of P minus {w}. Since w is wide, it has a link edge with an endpoint outside P. The same rank argument as the crossing-link argument above implies that L_w consists of the four star edges and one extra edge with an exterior endpoint; thus deg_F(w)=5.

There are four leaves of this star. Each has codegree one to w, except possibly one leaf u incident with the extra edge {u,t}, where t is outside P. The codegree-one leaves belong to Z. If the exceptional leaf u has codegree two to w, it too belongs to Z, as follows.

- If lambda(y_0,u)=4, u is adjacent to all five other vertices of P. The extra exterior neighbor t makes u wide, so its ordinary degree is at most seven.
- If lambda(y_0,u)=3, the neighbors of u include y_0,w and the other two codegree-four neighbors b,c of y_0, as well as t. Were deg_F(u)>=8, its supported link would have exactly those five vertices and at most two missing edges of K5. However, the link lacks wb and wc (w has only its star edges and {u,t} in its link, and hence no triples {u,w,b} or {u,w,c}), and also lacks y_0t (y_0 has no exterior neighbor). These are three distinct missing pairs, a contradiction.

The extra edge cannot have y_0 as its other endpoint, since y_0 has no exterior shadow-neighbor. Its exterior endpoint t has codegree one to w, so is also in Z. Therefore Z contains w, all four leaves, and an exterior vertex, giving z>=6. Since deg_F(w)=5, (1) gives y>=z+2>=8 and r>=14, a contradiction. This proves the claim.

### 5.2. Four narrow vertices with a common closed neighborhood

Fix any y_0 in Y. Its link K5-e has three codegree-four neighbors b,c,e, all narrow by Section 5.1, and two codegree-three neighbors p,q, the endpoints of the missing link edge. Define C={y_0,b,c,e}, P=C union {p,q}. Every member of C has closed shadow-neighborhood exactly P: for a codegree-four neighbor of y_0, the four distinct third vertices of their shared triples are precisely the other four vertices of P, and narrowness excludes any further neighbor. Thus C consists of four narrow vertices with the same five shadow-neighbors in P.

Each port p or q is shadow-adjacent to every member of C, and its link contains the three-edge star on C centered at y_0. Every triple of C belongs to F by saturation: otherwise all three centers would receive an edge on their existing five link vertices and no rank could exceed five. There is at least one wide port by the wide-neighbor witness.

### 5.3. A wide port of degree six or seven forces a complete four-vertex core

If a port p is wide and has degree at least six, its link is one of the two shapes in Section 5. Since lambda(y_0,p)=3, the cyclic four-vertex component has y_0 as a vertex of degree three and contains its three link-neighbors C minus {y_0}. Thus that component has vertex set exactly C. If it were K4-e, adding the missing triple {p,c,c'} (the absent pair in that component) would leave the link rank at p unchanged and both other centers narrow with unchanged support. Saturation forbids this. Hence deg_F(p)=7 and L_p=K4[C] disjoint union K2. In particular no triple {p,q,c} with c in C is present, since q lies outside the component on C.

Suppose the other port q is narrow. It already has four neighbors C and at most one additional shadow-neighbor. No additional neighbor outside P is possible: a triple through that neighbor and q must have its third vertex in C (which cannot have an exterior neighbor) or introduce a second additional neighbor. Nor can p be its fifth neighbor, since that would require a triple {p,q,c} for c in C. Therefore N(q)=C. All six triples through q with two vertices of C are forced by saturation, since all three centers are narrow and the proposed addition introduces no new neighbor. Thus deg_F(q)=6 and L_q=K4[C].

If q is wide of degree at least six, the same argument as for p forces degree seven and link K4[C] disjoint union K2.

There remains the possibility of a weak wide port q of degree at most five. The component of its link containing C is wholly inside C: no C vertex can have an exterior neighbor, and a triple {q,p,c} is forbidden by the link at p. The three-edge star on C belongs to L_q. If this component contains a cycle, saturation of any missing edge of its four-vertex component would force a complete K4, impossible at degree at most five. Therefore L_q[C] is precisely the star. Adding a missing edge between its leaves increases the rank of that component from three to four, and leaves the other centers narrow with unchanged support. Saturation requires the remainder of L_q to have rank exactly two, so it consists of exactly two forest edges. Hence q has ordinary degree five. The three leaves of C have ordinary degree seven (three internal C triples, three triples with p, one with q); y_0 has degree nine. Both p and q are low, and the external forest of rank two in L_q has at least two degree-one vertices, at most one of which can be in P (namely p). At least one exterior vertex therefore has codegree one to q and ordinary degree at most seven. Consequently z>=6, y>=z+2, contradicting (1). Thus this weak wide port is impossible.

### 5.4. The case of a weak wide port without a wide port of degree six or seven

Suppose instead p is wide with deg_F(p)<=5, and q is either narrow or weak wide. Since p has a crossing edge, its link has at most four edges corresponding to triples wholly in P. Three are the star on C centered at y_0.

If q is also weak wide, it too has at most one extra internal triple beyond its three-edge star. Each leaf c in C minus {y_0} lies in three triples of C, one star triple through p and one through q. At most two additional internal triples through the ports can contain it. It has no exterior triple since it is narrow with closed neighborhood P. Thus each leaf has ordinary degree at most seven. There are at least five low vertices (three leaves and two weak wide ports), with two of degree at most five, so y>=z+4 and r>=14, impossible.

If q is narrow, it has the four neighbors C and can have at most one additional neighbor. An exterior neighbor would require a triple with a member of C, contradicting its closed neighborhood, or another exterior neighbor, contradicting narrowness. Therefore its shadow-neighborhood is either C or C union {p}. All six triples {q,c,c'} with c,c' distinct in C are forced by saturation, since the three centers are narrow and already mutually shadow-adjacent.

Let k be the number of triples {p,q,c} with c in C. The three star edges in the link at p, at least one exterior edge, and its degree at most five force k<=1.

- If k=0, q has degree six. At p the component on C is isolated from other link vertices. It cannot be cyclic, since saturation would force it to be K4, contrary to deg_F(p)<=5. So it is the three-edge star. The three leaves in C have ordinary degree seven. We have at least five low vertices including p of degree at most five and q of degree six. The right side of (1) is at least 3+2+3=8, giving y+z>=13, impossible.
- If k=1, p has exactly its three star edges, the one triple through both ports, and one crossing triple: deg_F(p)=5. The unique c_0 in the triple with both ports is not y_0, since the two ports form the missing pair in L_{y_0}. Its ordinary degree is eight (three core triples, three through q, one star triple through p, and one through both ports). The other two leaves have ordinary degree seven, and q has degree seven. The unique crossing triple through p supplies an exterior vertex of codegree one to p, hence another low vertex. Thus z>=5, y>=z+2>=7, and x>=1 because of c_0, giving r>=13, impossible.

This excludes every possible weak wide port in the closed neighborhood of a degree-nine vertex.

## 6. Structural exclusion of deficit eight: finishing the regular blocks

Combining Sections 5.1--5.4, each degree-nine vertex belongs to a six-vertex block P consisting of four narrow vertices C, with two ports each either wide of degree seven and link K4[C] disjoint union K2, or narrow of degree six and link K4[C]. At least one port is wide of degree seven. The four triples of C and all twelve triples with one port and two vertices of C are present. No triple with both ports and a core vertex is present, by the link at the wide port. Since the four narrow vertices have no exterior neighbors, they all have degree exactly nine.

These blocks are pairwise disjoint. Indeed, the closed neighborhoods of their degree-nine vertices uniquely identify P. Different blocks cannot share a degree-nine vertex; their ports are low, and each port's core C is uniquely determined by its K4 link component (or its entire K4 link if narrow). Thus different blocks cannot share a port either. Every vertex of Y lies in one such block. Write y=4b, where b is their number.

### 6.1. Two regular blocks

If b>=2, the disjoint six-vertex blocks force b=2, y=8, z=4, x=0. All four ports have ordinary degree six or seven, and at least one in each block has degree seven. But the defect equation (1) with y=8 and z=4 would require every port to have degree six (each contributes at most two). Contradiction.

### 6.2. One regular block

If b=1 then y=4 and z<=4. The block has two low ports. If one is narrow of degree six, the wide degree-seven port's exterior K2 must have both endpoints among low vertices outside the block: no core vertex is eligible, and the narrow port has neighbors only C. The four low vertices then contribute at least 2+1+1+1=5 in (1), contradicting y=4. Thus both ports are wide of degree seven. Each has a K2 with two distinct low endpoints, so z>=3.

All six vertices outside P are in X or Z. No exterior degree-eight vertex can be adjacent to an inner vertex of P, whose neighborhood is locked inside P, or to a port of P, whose only non-core neighbors have codegree one and are necessarily low. Consequently each exterior degree-eight vertex, which has shadow degree five, is adjacent to all five other exterior vertices.

If z=3, there are five degree-eight vertices outside P and one low vertex w. Equation (1) forces deg_F(w)=6. The K2 of either port must involve w, so w has at least the five exterior degree-eight neighbors and a port neighbor, and is wide. Its link (K4-e) disjoint union K2 has at most four neighbors of ordinary degree at least eight (the K2 endpoints have codegree one). Contradiction.

If z=4, there are four degree-eight exterior vertices C' and two low exterior vertices w,t, both of ordinary degree seven by (1). Every member of C' has all five other exterior vertices as shadow-neighbors. At least one of w,t, say w, belongs to a K2-port triple of the first block: a used port cannot find its two low endpoints solely within its own block. Since both endpoints of such a port triple are low and w already has the four C' neighbors, w is wide. Its link K4 disjoint union K2 has the four C' vertices as the K4 component, since none of them can have codegree one to w.

The other exterior low vertex t also has four C' neighbors. Any additional neighbor would be low, because every inner vertex of P is confined to P and all other exterior vertices already belong to C'. A triple giving such a neighbor cannot use a vertex of C': the low neighbor would have to be either a port of P or w, whose K4 and K2 components prohibit triples with t and a member of C'. It must therefore be a low-only triple, yielding two distinct additional low neighbors. Thus either t has only four shadow-neighbors, implying degree at most six, or t is wide. The former contradicts degree seven. In the latter case its link is K4[C'] disjoint union K2, just as for w. Saturation forces every triple of the four mutually adjacent narrow vertices C'. Both low ports have complete K4 links on C'. Therefore every member of C' lies in at least 3+3+3=9 triples, contradicting its degree eight.

This excludes b=1.

### 6.3. No degree-nine vertex

If b=0, equation (1) forces z=0 and all twelve vertices have ordinary degree eight. Their shadow G is five-regular. Every triangle of G must be a hyperedge: adding a missing triple with all three pairs in the shadow preserves the five-vertex link supports and hence cannot create a six-star. For any v, G[N(v)]=L_v=K5-2e. Thus P={v} union N(v) induces K6 minus two edges, and its six-vertex complement U also induces K6 minus two edges: the cut has size 5*6-2*13=4, and the equal degree sums give thirteen edges on U.

Each cut edge lies in a triangle, so must share a cut endpoint with some other cut edge. If the two missing edges of either part are disjoint, every vertex on that side has cross-degree at most one. On the opposite side, at most one vertex can have cross-degree two (all others at most one). Then at most two cut edges could be in a crossing triangle, contrary to all four being shadow edges.

Hence the two missing edges in each part have a common endpoint. Let a_P and a_U be these respective endpoints; each has cross-degree two, while the other endpoints of its two missing edges have cross-degree one and the remaining three vertices have cross-degree zero. Every cut edge must meet a_P or a_U. These two vertices cannot be adjacent, since that would leave at most three distinct edges incident with their union. Therefore each central vertex is joined across the cut to the two cross-degree-one vertices of the opposite part. At a_P, its three internal neighbors induce a triangle and have cross-degree zero, while its two external neighbors are adjacent to each other. There is no edge between these internal and external neighbors. Its neighborhood graph has only four edges, contradicting its link having eight edges.

All possible b have been excluded. This proves conventionally that deficit eight is absent. The proof uses saturation and the explicit residual reduction above; it requires no further residual inequality.
