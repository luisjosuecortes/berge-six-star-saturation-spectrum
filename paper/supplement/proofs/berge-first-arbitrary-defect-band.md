# Exact arbitrary-order spectrum in the first total-degree defect band

Write n for the order, m for the size, and D=10n-3m. The following is a kernel-certified strengthening of the arbitrary-order residual reduction.

**Theorem.** If 0<=D<=10 and D+3m=10n, a saturated simple three-uniform Berge-six-star-free system exists if and only if there is a natural c with m=20c and n=6c or n=6c+1.

**Proof.** Delete isolated complete six-blocks, retaining the isolated saturated residual Z with unchanged defect. The general structural bound gives |Z|+11|H_cross|<=D. Since D<=10, no crossing degree-ten vertex remains. Every vertex in Z therefore has degree at most nine. Let Y,W,L be the residual sets of degree nine, degree at most eight, and degree at most seven, respectively. We have |Y|+|W|=|Z|, |L|<=|W|, and |Y|<=4|L| by the established wide-neighbor counting lemma. The defect budget gives |Z|+|W|+|L|<=D. If |Z|>=7 then |W|+|L|<=3. If |L|=0 then |Y|=0, impossible; otherwise |L|=1 (by nesting), |W|<=2, |Y|<=4, and |Z|<=6, again impossible. Hence |Z|<=6.

A saturated system on at most six vertices must contain every triple, since no six-star could arise from any insertion on so few vertices. The residual is thus the complete triple system of order r=|Z|, 0<=r<=6. Its defect is 10r-3 binom(r,3), whose values for r=0,...,6 are 0,10,20,27,28,20,0. The bound D<=10 leaves only r=0,1,6. Complete six-block padding yields n=6c or 6c+1 and m=20c, absorbing r=6 into c. Conversely, the empty hypergraph on zero or one vertex is saturated, and padding it by c complete six-blocks gives the required realization. QED.

Lean: `CampaignII/BergeSmallArbitraryDefect.lean`, principal statement `CampaignII.Berge.arbitrary_first_defect_band`. Final individual run and integrated audit exit zero; only the standard foundational axioms occur. This theorem does not classify the larger defect values or all orders at general sizes.
