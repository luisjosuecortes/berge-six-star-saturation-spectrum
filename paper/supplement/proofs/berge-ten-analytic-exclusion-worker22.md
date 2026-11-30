# An enumeration-free obstruction at order ten

Worker 22, Corte10. Let E be a saturated 3-uniform hypergraph avoiding a Berge K_{1,6}. Write d(x) for its degree, s(x) for its number of shadow neighbors, and D=sum_x(10-d(x)). We prove the stronger statement that order ten and D<=25 are impossible. In particular 25 triples on ten vertices are impossible, since D=100-3|E|=25.

## A weighted shadow cut

Fix a vertex v of degree at least eight. Its shadow N has five vertices; its exterior R=V\\(N union {v}) has four. Every x in N has v as a shadow neighbor, and codeg(v,x) is at most the number of its neighbors in N: distinct triples through v and x supply distinct third vertices in N. Thus, summing over x in N,

    5+2d(v)+cut(N,R) <= sum_N s(x).

Here the codegree sum is 2d(v). Every y in R has no adjacency to v and at most three neighbors in R, so

    sum_R s(y) <= 12+cut(R,N).

The two cuts are equal by shadow symmetry. Hence

    2d(v)+sum_R s <= 7+sum_N s.                 (1)

This keeps the actual shadow sizes and does not assume a narrow link at every vertex.

## No degree ten

The degree cap ten follows from star-freeness. A nonisolated degree-ten center on ten vertices forces D>=29 by the existing small-crossing lemma. An isolated degree-ten center has a complete six-block and a complete four-vertex complement, hence 20+4=24 triples and D=28. Both contradict D<=25.

Set c(x)=max(8-d(x),0), Y={d=9}, L={d<=7}, J={d<=5}, and H={d>=8}. From d<=9,

    sum c = D-20+|Y| <= 5+|Y|.                 (2)

Each low vertex costs at least one and each weak vertex at least two more: |L|+2|J|<=sum c. If some degree is at most three, this inequality strengthens by two.

## No degree nine

A regular six-block has defect at least ten. The individual exterior-degree bound for a regular block is choose(10-7,2)+2=5, so the four exterior vertices contribute at least twenty defect. Such a block is therefore impossible.

Suppose v has degree nine. By the localized regularity theorem every nine-vertex must now see a weak wide vertex (degree at most five, at least six shadow neighbors). Each weak wide vertex has at most two nine-neighbors, so |Y|<=2|J|. Combining with (2) gives |L|<=5.

For a low vertex a write h(a) and y(a) for the numbers of its high and nine shadow neighbors. Its low shadow neighbors lie in L\\{a}, so s(a)+1<=h(a)+|L|. The codegree budget gives

    s(a)+h(a)+y(a)<=2d(a).

Apply this to a weak wide neighbor of v. Since s>=6, y>=1, and d<=5, we get |L|>=4. Thus no degree can be at most three: its two extra cost units would imply |L|+2<=5 using (2) and |Y|<=2|J|. Consequently every vertex has degree at least four, hence at least four shadow neighbors.

Every high vertex has shadow size five. For a low neighbor x of v, if x is narrow then s(x)<=5. A wide vertex of degree six or seven has exactly six shadow neighbors by the K4-plus-pair link structure. For a weak wide neighbor of v, the inequalities above and y(x)>=1, d(x)<=5, |L|<=5 imply 2s(x)+2<=15, so s(x)<=6. Therefore

    sum_N s <= 25+|N intersect L|,
    sum_R s >= 20-|R intersect L|.

Equation (1) at d(v)=9 gives 11+sum_R s<=sum_N s. Hence 6<=|N intersect L|+|R intersect L|<=|L|<=5, a contradiction.

## The cap-eight case

Now Y is empty, so sum c<=5 and |H|>=5. Each degree is at least three. The elementary pair bound d(x)<=choose(s(x),2) gives

    2s(x)+c(x)>=10.

Indeed for s>=5 the inequality is immediate; s<=2 is incompatible with d>=3, s=3 gives d<=3, and s=4 gives d<=6.

If no wide vertex exists, choose v in H. Then d(v)=8, sum_N s<=25, and 2sum_R s+sum_R c>=40. Since the latter cost sum is at most five, sum_R s>=18, contradicting (1).

Otherwise choose a wide vertex w, preferring a weak wide vertex if one exists. There is at most one weak vertex, since two of them alone would cost at least six. Every other vertex x satisfies s(x)<=5+c(x): narrow vertices do so immediately, and strong wide vertices have s=6 and d<=7. Every wide vertex sees at most four high vertices. For strong wide vertices this follows from the four-core plus two codegree-one low endpoints; for weak wide vertices it follows from s+h<=2d<=10 and s>=6. Thus some v in H does not see w, and w lies in R. For N we have

    sum_N s <= 25+sum_N c.

For each x in R, s(x)+c(x)>=5, while w has s(w)>=6 and c(w)>=1, so

    sum_R s+sum_R c >= 22.

Apply (1) at d(v)=8, obtaining

    31 <= 25+sum_N c+sum_R c.

The disjoint regions N,R have combined cost at most five, again impossible.

All cases are excluded. This proof uses only degree and shadow budgets, the existing certified local regularity and link lemmas, and literal finite incidence. It contains no hypergraph enumeration, numerical solver, or computational case-tree assumption.

## Formal correspondence and verification

New module: formalizacion/CampaignII/BergeTenAnalyticExclusion.lean.
Theorem CampaignII.Berge.TenAnalytic.impossible E hs hn hD : False, where hn is Fintype.card V=10 and hD is totalDefect E<=25. The other three printed main theorems are cut, maxeight_impossible and maxnine_no_nine. All four depend exactly on [propext, Classical.choice, Quot.sound]. Final successful session 33465, CPU0, one thread, timeout75; exit code zero. The .olean and actual log/exit records were emitted. There are two harmless unused-Fintype linter warnings. No sorry/admit, no historical rebuilds, no root edits. The proof strengthens the prior exact enumeration at (10,25) to a kernel-certified, purely structural obstruction.
