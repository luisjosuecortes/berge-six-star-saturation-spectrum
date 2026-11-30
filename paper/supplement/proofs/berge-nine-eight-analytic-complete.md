# Order-nine degree-eight exclusion by crossing charges

This is the conventional counterpart of the literal Lean modules
`BergeNineEightCrossingBudget`, `BergeNineEightExteriorBudget`,
`BergeNineEightCharges`, `BergeNineEightSpokeProfile`,
`BergeNineEightCover`, and `BergeNineEightComplete`. Their final
successful exit files are retained in the corte10/corte11 verification
directories. The result needs saturation, not merely freeness.

Let (E) be a simple saturated triple system of order nine and maximum degree at most eight. Suppose (v) has degree eight. Put (N=N(v)), (P=\{v\}\cup N), (Q=V\setminus P). The sizes are (5,6,3), respectively. The link of (v) is (K_5) minus two distinct edges. They are either incident or disjoint. For (x\in N), write (k_x=\lambda(v,x)), and (J_x) for the shadow of (x) in the eight triples incident with (v). Thus (J_x\subseteq N(x)\cap P), and (|J_x|=k_x+1) because every such triple contains (v,x) and a distinct third vertex.

There are only two possible codegree profiles:
* disjoint missing edges: four codegrees three and one codegree four;
* incident missing edges: one codegree two, two codegrees three and two codegrees four.

In the second case the unique codegree-two vertex (w) belongs to neither (J_x) of the codegree-three vertices: the two missing pairs are exactly the pairs joining (w) to those two vertices. These are elementary checks of the two five-vertex link graphs; the Lean proof normalizes the labels by an actual permutation, then checks the finite arithmetic on the spokes only.

For (x\in N) let (t_x) count triples incident with (x) not contained in (P), and let (b_x) count those whose other two vertices are in (Q). All (k_x) spokes through (v,x) lie inside (P), so (t_x+k_x\le d(x)), and (b_x\le t_x).

Define disjoint charge families
[
 A=\{x\in N:k_x\ge3,\ d(x)\le5\text{ or }s(x)\ge6\},\quad
 B=\{x\in N:k_x=2\},\quad
 L=\{x\in N:k_x=3,\ d(x)\ge6,\ s(x)\le5\},
]
where the first predicate means (k_x\ge3\) and at least one of the two other conditions. Put (A_3=\{x\in A:k_x=3\}). The charge families satisfy the following bounds.

**Full crossing charges.** For (x\in A),
[
 d(x)+2t_x\le8+1_{k_x=3}.
]
For a weak vertex (d\le5), the disjoint spoke count gives (d+2t\le3d-2k\le15-2k). For a strong wide vertex, its link is (K_4) or (K_4-e) on a four-core plus a disjoint pair. The vertex (v) belongs to its core, since its codegree is at least three, whereas exceptional endpoints have codegree one. All the other vertices in (J_x) belong to that same core: a link edge through (v) cannot be the exceptional pair. The inner shadow has size (k_x+1\ge4), so the core equals (J_x\subseteq P), forcing (k_x=3) and at most one crossing (the exceptional pair). Also (d(x)\le7). The displayed bound follows.

**Special one-interior charges.** For (x\in B), (d(x)+2b_x\le11). A weak vertex has (b\le t\le d-2), giving (d+2b\le11). A strong wide vertex has (J_x) of size three in its four-core, so at most one core vertex can lie in (Q); only its exceptional link pair can give an edge with two exterior vertices. Thus (b\le1). A narrow vertex has at most two exterior shadow-neighbors since it already has three in (J_x\subseteq P), and again (b\le1). In both latter cases (d+2b\le10).

Every remaining vertex has (d\le8). Summing the charges over (N) yields
[
 \sum_Nd+2\sum_A t+2\sum_B b\le40+|A_3|+3|B|.\tag{1}
]

**Coverage of crossings.** If a crossing triple meets (A), charge it there, with at most two exterior incidences. Otherwise, every interior vertex in that triple is in (B\cup L): it cannot be (v), and any uncharged codegree-four vertex is narrow with all five inner shadow-neighbors in (P), hence cannot cross. A vertex in (L) has four inner shadow-neighbors, so at most one exterior shadow-neighbor. A crossing that meets the unique possible (w\in B) cannot also meet (x\in L): it would make (x) see its four inner neighbors, the absent (w\notin J_x), and an exterior endpoint, six in total. Hence a crossing meeting (B) is a one-interior/two-exterior edge counted by (b_w). Every other crossing has precisely two interior vertices, both in (L), and one exterior vertex; a fixed interior pair determines at most one such edge because each (L)-vertex has at most one exterior neighbor. The exterior system has at most one wholly exterior triple. It follows that
[
 \sum_Q d\le3+2\sum_A t+2\sum_B b+\binom{|L|}2.\tag{2}
]
This argument uses actual triples: the two-interior family injects into the pairs of (L), and the remaining families are covered by the specified incident sets. Overcounting crossings in (2) is harmless.

Since (A_3,L) partition the codegree-three neighbors, either (|B|=0, |A_3|+|L|=4), or (|B|=1, |A_3|+|L|=2). In either case
[
 |A_3|+3|B|+\binom{|L|}2\le6
]
by checking (0\le |L|\le4). Adding (1), (2), and (d(v)=8) gives
[
 3m=\sum_Vd\le8+40+3+6=57 .
]
Thus at (m\ge20) there is no degree-eight vertex under cap eight.

In particular the pair ((9,20)) has no degree ten (isolated gives 21 edges, crossing gives at most 16); no degree nine by the separate crossing-charge theorem; and no degree eight by this theorem. The remaining cap-seven case is excluded by `NineSeven.maxseven_impossible`, with a conventional proof in `berge-nine-analytic-maxseven-worker22.md`. This completes the analytic exclusion of ((9,20)).

The same cap-nine charging argument for a degree-nine center at order nine, described in `berge-nine-analytic-high-worker22.md`, also works at order eight: the exterior has only two vertices, and hence zero wholly exterior triples. The bound (57=9+5\cdot9+3) becomes (54=9+5\cdot9). The corresponding new Lean theorem is `NineAnalytic.eight_degree_nine_sum_bound` (module `BergeEightAnalyticHigh`), proving that a saturated ((8,m\ge19)) with cap nine has cap eight. The separate analytic cap-eight proof `berge-eight-analytic-exclusion-worker23.md` then excludes ((8,19)).

All these reductions and the two final literal exclusions compile in Lean with only the standard foundational axioms. The final global theorem in `BergeFullSpectrumAnalytic.lean` uses this structural proof, not the RUP or clique-cover refutations. The separate `BergeFullSpectrum.lean` retains the checked finite proof for ((8,19)) as an alternative.
