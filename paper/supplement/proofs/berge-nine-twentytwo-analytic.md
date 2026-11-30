# Analytic exclusion of order nine, size twenty-two

This proof is kernel-certified in `CampaignII/BergeNineTwentyTwoAnalytic.lean` and integrated in `BergeSpectrumTwoObligations.lean`. It concerns actual saturated simple triple systems, not arbitrary link-mask assignments.

Let (E) be saturated, (n=9), (D=10n-3m\le24), and suppose (d(x)\le8) for every vertex. Put (s(x)=|N(x)|) for the shadow degree, (c(x)=8-d(x)), (C=\sum c(x)\le6), (H=\{d=8\}), (L=\{d\le7\}), (W=\{s\ge6\}). In particular (|L|\le6), (|H|\ge3), and (d(x)\ge2). A vertex with degree at least eight has exactly five shadow-neighbors; a strong wide vertex (degree at least six and shadow degree at least six) has a four-core plus one exceptional pair as its supported link, hence (s=6,d\le7). Every endpoint of that pair has degree at most seven, since its codegree with the wide center is one. Every weak wide vertex has degree at most five. Charging one to each shadow-neighbor and one further unit to each degree-eight neighbor yields (s+h\le2d\le10), so a weak wide vertex sees at most four high vertices. The same is true of a strong wide vertex, whose high neighbors lie in its four-core.

We will use
[
 d(x)\le\binom{s(x)}2,\quad 2s(x)+c(x)\ge10,\quad s(x)\le5+c(x).
]
For the second inequality, if (s\ge5) it is immediate; if (s\le4), the pair bound and (d\ge2) leave only (s=3,4), giving the result directly. For the third, narrow vertices have (s\le5); a strong wide has (s=6,c\ge1); a weak wide has (s\le8,c\ge3).

## The weighted shadow cut

Fix (v\in H), put (N=N(v)) and (R=V\setminus(N\cup\{v\})); their sizes are 5 and 3. For each (x\in N), the other endpoints of its codegree-(\lambda(v,x)) triples with (v) lie in (N\cap N(x)), and are distinct. Thus
[
 1+\lambda(v,x)+|N(x)\cap R|\le s(x).
]
The cut between (N,R) is symmetric, and each (y\in R) has (s(y)\le2+|N(y)\cap N|). Summing and using (\sum_{x\in N}\lambda(v,x)=16) gives
[
 15+\sum_R s\le\sum_N s.\tag{1}
]
This is the literal incidence inequality `NineTwentyTwo.cut`.

If (w\in W\cap R), then (s(w)+c(w)\ge7), while (s+c\ge5) elsewhere. Hence (\sum_R(s+c)\ge17). On the other hand (\sum_Ns\le25+\sum_Nc). Together with (1), these imply (32\le25+C\le31), impossible. Therefore every wide vertex is adjacent to every high vertex.

If (W=\varnothing), (1) gives (\sum_Rs\le10); the inequality (2s+c\ge10) gives (2\sum_Rs\ge30-C\ge24), a contradiction. Thus (W\ne\varnothing). Since every wide vertex sees at most four high vertices, (|H|\le4) and (|L|\ge5). There is no vertex of degree at most five: such a vertex would cost at least three units, in addition to at least one for each other low, giving (C\ge |L|+2\ge7).

Now every degree is 6, 7 or 8, and every wide vertex has shadow size exactly six. The pair bound gives (s(x)+c(x)\ge5+1_{x\in L}) (check degree 6 with (s\ge4), degree 7 with (s\ge5), and degree 8 with (s=5)). Consequently
[
 15+|L|\le\sum_Rs+C,
 \qquad \sum_Ns\le25+|W|.
]
Indeed the first inequality counts (s+c\ge5+1_L) on (R) and (c\ge1_L) elsewhere. By (1), (|W|\ge5+|L|-C\ge4). If every wide vertex had degree six, then (C\ge |L|+|W|\ge9), impossible. Thus some wide vertex (a) has degree seven. Its link is the complete (K_4) on a four-core plus a disjoint pair; since it sees every high vertex and the exceptional endpoints are low, all of (H) lies in that core. Every two distinct high vertices therefore lie together in a triple through (a). For any (v\in H), the disjoint sets (H\setminus\{v\}) and (W) lie in (N(v)), giving
[
 5=|N(v)|\ge |H|-1+|W|\ge6.
]
This completes the cap-eight contradiction.

For the particular target ((9,22)), degree ten is impossible by the complete-six isolation and crossing bounds: an isolated degree-ten neighborhood would give (m=20+\binom33=21); a crossing one gives (m\le15+\binom33=16). With maximum degree nine, the order-nine crossing charge bound (the separate proof `berge-nine-analytic-high-worker22.md`) rules out a degree-nine vertex whenever (m\ge20). The preceding cap-eight argument applies, since (D=24). Thus there is no saturated realization of ((9,22)).

Lean declarations: `NineTwentyTwo.maxeight_impossible`, `spectrum_nine_twentytwo_impossible`. The successful final logs in `formalizacion/verificacion/corte11/` are `berge-nine-twentytwo-analytic-03.log/.exit` and `berge-spectrum-two-obligations-01.log/.exit`. Only the standard foundational axioms occur. Earlier failed elaborations are not proofs.
