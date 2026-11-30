# Conventional exclusion at order nine, twenty edges, maximum degree seven

Worker 22, Corte10. This is a purely analytic conventional proof; it is not claimed as a checked Lean declaration. Let E be a saturated 3-uniform Berge-K_{1,6}-free hypergraph on nine vertices with twenty triples and maximum degree at most seven. The degree sum is sixty, and the total deficit from seven is three. In particular all degrees are at least four, at most one vertex is weak (degree <=5), and every degree at least six with shadow size at least six has the four-core plus exceptional pair link structure. Write s(x) for shadow size.

## No wide degree-seven vertex

Suppose v has degree seven and is wide. Its link is K4 on S plus a disjoint pair, where |S|=4. Put F=S union {v}, |F|=5, and Q=V\\F, |Q|=4. Every vertex in F sees all other vertices in F: the triples through v with any two distinct vertices of S supply those shadow pairs.

Call a vertex of F strong wide if d>=6 and s>=6. Let w be their number; w>=1 because v is one. Each strong wide u in F has exactly one incident crossing edge, and it contains two vertices outside F. For u=v this is the given link structure. For u in S, its codegree with v is three, so v belongs to its four-core rather than its exceptional pair. The three edges through v,u and the other members of S force these three members into its four-core too. Thus its four-core is F\\{u}; its exceptional pair is outside F.

Any nonweak F vertex which is not strong wide is narrow, and so sees at most one vertex outside F (it already sees the other four members of F). A weak F vertex, if present, is not v, has at least three incident triples entirely in F (the spokes through v), and hence at most two incident crossing triples. There is at most one weak vertex globally.

A triple with two F vertices and one Q vertex cannot use any strong-wide F vertex, and at least one of its two F members is narrow (because there is at most one weak vertex). Thus its F pair determines at most one such triple: the narrow member sees at most one Q vertex. There are at most choose(5-w,2) such triples. A triple with one F vertex and two Q vertices cannot use a narrow F vertex, so there are at most w+2j such triples, where j=1 if F contains a weak vertex and j=0 otherwise. The four-vertex exterior has at most four internal triples, supplying at most twelve degree incidences. Therefore

    sum_Q d <= 12+choose(5-w,2)+2w+4j.

For 1<=w<=5 and j=0 the right side is at most 22. But sum_Q d>=4*7-3=25. If j=1 then w<=4, so the right side is at most 24. At least two deficit units have already been spent at the weak vertex inside F, so sum_Q d>=27. Both contradictions exclude wide degree-seven vertices.

## Tight cuts at the narrow seven-vertices

Let H={d=7}; its vertices are now narrow and have exactly five shadow neighbors by the elementary pair bound. For v in H, let N=shadow(v) and R=V\\(N union {v}), of sizes five and three. The codegree cut argument gives

    5+14+cut(N,R)<=sum_N s,
    sum_R s<=6+cut(R,N),

hence

    13+sum_R s<=sum_N s.                       (2)

If equality holds in (2), then each neighbor x of v satisfies

    codeg(v,x)=|shadow(x) intersect N|.          (3)

Indeed, the first cut bound sums the individual bounds codeg(v,x)<=|shadow(x) intersect N|, and the exact decomposition s(x)=1+|shadow(x) intersect N|+|shadow(x) intersect R| for x in N. The second cut bound has only nonnegative slack. Equality of (2) forces equality of both bounds, hence every summand of the first slack vanishes.

Equivalently (2) says that the signed sum of shadow deviations,

    sum_N (s-5) - sum_R (s-5),

is at least three. Only vertices of degree below seven contribute to this sum. A degree-six vertex has 4<=s<=6 by the pair bound and the strong-wide structure; a vertex of degree four or five has 4<=s<=8.

The degree deficit three has exactly three integer partitions.

### Three degree-six vertices

There are six degree-seven vertices and three degree-six vertices. Each of the latter contributes at most one to the signed sum. Thus equality holds for every v in H, and each of the three deficient vertices contributes exactly one. A degree-six vertex with shadow size five could never contribute one. One with shadow size four would have to avoid every H vertex, leaving at most two shadow neighbors, impossible. Consequently all three deficient vertices are wide, with shadow size six, and each sees exactly H.

Choose such a wide degree-six vertex u and an endpoint a of its exceptional link pair. Then a is in H and codeg(u,a)=1. Equality at a and (3) give

    |shadow(a) intersect shadow(u)|=1.

As shadow(u)=H, a sees at most one high vertex and at most the three remaining low vertices. Its shadow size is at most four, contradicting its degree seven.

### One degree-four vertex

There are eight degree-seven vertices and one deficient vertex u of degree four. Since its shadow size is at least four, if u lay in R for any v in H then it could contribute at most one, contradicting (2). Thus it belongs to every such N, has shadow size eight, and its contribution is exactly three. Equality in (2) holds for every v in H. Since u is adjacent to everyone else, (3) implies codeg(v,u)=4 for every v in H: v has five shadow neighbors, of which exactly one is u itself. Summing these eight codegrees contradicts the codegree sum 2d(u)=8.

### One degree-five and one degree-six vertex

There are seven degree-seven vertices. Let u have degree five and z degree six. The latter contributes at most one to the signed sum. If u lay in R for some v in H, its contribution would be at most one as well, violating (2). Thus all of H sees u, and s(u)=7 or 8.

If s(u)=7, it contributes two for every v in H. The contribution of z must be one for every such v. As above this is impossible: s(z)=5 gives zero, s(z)=4 forces it to avoid all seven high vertices although there is only one other low vertex, and s(z)=6 forces it to see all seven although its shadow size is six.

If s(u)=8, it contributes three for every v in H. The contribution of z must always be nonnegative. If s(z)=4 this forces avoidance of all H, again impossible; if s(z)=6 this forces adjacency to all seven H vertices, again impossible. Hence s(z)=5, equality holds in (2) for every v in H, and (3) gives codeg(v,u)=4 for all seven degree-seven vertices. Their codegrees already sum to twenty-eight, exceeding 2d(u)=10.

This exhausts the maximum-degree-seven case (maximum degree <=6 is already incompatible with degree sum 60). It uses no enumeration of hypergraphs, only the three integer deficit partitions. The proof relies on the existing literal degree-six/seven wide-link and codegree-one pair lemmas; its crossing-incidence count and equality-of-cut argument have not been kernel-checked here. It does not resolve the max-eight branch for twenty edges.
