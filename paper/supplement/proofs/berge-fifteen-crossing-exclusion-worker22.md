# Crossing exclusion in the fifteen-vertex residual

Worker 22, Corte10. Let E be a saturated 3-uniform Berge-K_{1,6}-free hypergraph, Z its residual after removing the isolated complete six-blocks, and D its total degree defect. Assume |Z|=15 and D≤30. We prove no degree-ten center in Z has a crossing.

Suppose v is such a center. The certified sharp bound 7|Z|+43|H|≤5D, where H is the set of crossing degree-ten centers, gives |H|≤1. Thus H={v}. Its closed shadow neighborhood P has six vertices and is contained in Z by residual isolation. Its local defect is at least seventeen by the crossing-neighborhood lemma. The exterior Q=Z\P therefore has nine vertices and defect at most thirteen. Every exterior vertex has degree at most nine: a degree-ten vertex there would be a second member of H. Moreover every degree-nine exterior vertex has its entire closed shadow neighborhood in Q. Residual isolation keeps its neighbors in Z, and exterior_high_not_adjacent_degree_ten excludes adjacency into P.

Let Y, W, L, T be the subsets of Q defined by degrees equal to nine, at most eight, at most seven, and at most six respectively. Each y in Y has a wide neighbor, which belongs to Q by the preceding closure property, and is low (degree ≤7) by the high-degree shadow bound. Each low vertex has at most four degree-nine neighbors. Thus |Y|≤4|L|. We have |Y|+|W|=9, L⊆W, and
  9+|W|+|L|+|T| ≤ sum_{x∈Q}(10-degree(x)) ≤13.
These inequalities imply |L|=2, |W|=2, |Y|=7, |T|=0. In particular every vertex of Q has degree at least seven.

For any y in Y the local strong-wide regular-block theorem applies: its closed neighborhood lies in Q, whose degrees are between seven and nine. Obtain a regular block with four core vertices C containing y and two ports P_y. Both ports have degree at most seven and lie in Q, so P_y=L. Choose w in Y outside C; this is possible because |Y|=7>4=|C|. Its regular block has core A and the same port set L. Choose any port a in L. The certified characterization of a regular port's core as the shadow neighbors of a with codegree at least two gives C=A. But w∈A and w∉C, contradiction.

This proves the literal ambient statement residual_fifteen_no_crossing_defect_thirty, not merely an arithmetic obstruction or a finite search. It does not exclude the case with no crossing degree-ten center; that case is a separate proof obligation.

Formal source: CampaignII/BergeFifteenCrossingExclusion.lean. Successful session 25051, CPU0, one thread, timeout75; exit 0. All three theorem axiom lists are exactly [propext, Classical.choice, Quot.sound]. The only warning concerns an unused Fintype section variable in the first counting lemma. Final log and exit record: formalizacion/verificacion/corte10/berge-fifteen-crossing-worker22.log and .exit. No root edits or historical rebuilds.
