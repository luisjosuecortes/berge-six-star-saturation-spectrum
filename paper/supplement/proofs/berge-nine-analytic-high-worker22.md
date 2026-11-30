# Analytic degree-nine obstruction at order nine

Worker 22, Corte10. Let E be saturated, 3-uniform, and Berge-K_{1,6}-free on nine vertices, with maximum degree at most nine. We prove that a degree-nine vertex forces at most nineteen edges. The argument is purely structural.

Fix a degree-nine center v with closed shadow P of size six, its shadow N of size five, and Q=V\\P of size three. The link at v is K5 minus one pair p. The three vertices N\\p have codegree four with v, and the two ports p have codegree three. Let C={v} union (N\\p), a four-set. Every port sees every vertex of C, since the triples with v, that port and each of the three core leaves are present.

For x in N define t(x) as the number of incident edges not contained in P. Every edge through v is contained in P, so the t(x) crossing edges and the codeg(v,x) edges through v and x are disjoint. In particular t(x)+codeg(v,x)<=d(x). Define A to be the weak or wide vertices in N: d(x)<=5 or s(x)>=6.

For each x in A,

    d(x)+2t(x)<=9.                             (1)

If d(x)<=5, then codeg(v,x)>=3 and t(x)<=2, giving (1). Otherwise x is strong wide (d>=6). A codegree-four neighbor with d>=6 must be narrow, so x is a port. Its strong-wide link is supported on a four-core S and an exceptional pair q, with the link on S allowed to be K4 or K4 minus an edge. The vertex v is in S, since its codegree with x is three rather than one. The three known spokes through v and x force the other three core leaves into S as well: a link edge containing v cannot be the exceptional pair. Thus S=C. All crossing edges through x must be the single exceptional pair lifted to a triple, so t(x)<=1. Also d(x)<=7 by wide structure, giving (1).

Every edge meeting both P and Q contains a member of A. Suppose otherwise. It cannot contain v. If it contains a codegree-four leaf, that leaf is narrow (not in A) and its entire closed shadow is P by the certified codegree-four closed-neighborhood lemma, contradicting the crossing. The crossing is therefore disjoint from C. It meets P, so choose a port x in the crossing. This port sees all four vertices of C and also the other two members of the crossing, disjoint from C. Hence s(x)>=6, contradicting x not in A.

The three-vertex exterior has at most one internal edge, giving at most three exterior degree incidences. Each crossing contributes at most two exterior incidences. The set of crossing edges is contained in the union of the crossing families of A. Thus

    sum_Q d <= 3+2 sum_A t.

On N, apply (1) to A and the degree cap nine elsewhere:

    sum_N d+2 sum_A t <= 45.

Adding the degree-nine center gives

    sum_V d = 9+sum_N d+sum_Q d <= 9+45+3=57.

As sum_V d=3|E|, the presence of twenty or more edges is impossible. This establishes the entire capped-nine degree-nine branch for both twenty and twenty-two edges on nine vertices.

## Formal correspondence and validation

New module formalizacion/CampaignII/BergeNineAnalyticHigh.lean. Its declarations regional_degree_sum and exterior_degree_budget count actual incidences; cross_add_codegree and strong_wide_crossing_bound implement the two local estimates; degree_nine_sum_bound proves the bound 57; degree_nine_impossible gives max degree <=8 under the explicit hypotheses of order nine, at least twenty edges, saturation and maximum degree <=9. The four printed main axiom lists are exactly [propext, Classical.choice, Quot.sound]. Final session 42578, CPU0 -j1 timeout75, exit 0; generated .olean and actual log/exit records are present. Three unused-Fintype warnings are harmless. No historical builds or root edits. The cap-eight branch at twenty edges is not covered by this module.
