# Rank and degree profiles near the minimum size

Let E be a finite simple 3-uniform Berge-six-star-saturated hypergraph. Write n for its order, m for its number of edges, L for its actual vertices of ordinary degree at most four, and A for the complement of L. The word active refers to A, not to the high-degree sets used in the upper-defect arguments. Let C be the actual rank-deficient set (vertices without a five-witness).

The new module `formalizacion/CampaignII/BergeNearMinimumProfile.lean` proves the following structural statements:

* If 3m+9 <= 5n, then |L| is two or three and C=L.
* If |L|=2 in that range, the sum of degrees on L plus the total excess above degree five on A is at most one. If |L|=3, the same sum is at most six.
* If 3m+11 <= 5n, then |C|=|L|=3 and the sum of degrees on L plus active excess is at most four.
* If 3m+12 <= 5n, then L is an isolated complete triple, its three vertices have degree one, and every vertex outside L has degree five and full rank.

These statements concern the lower edge endpoint; 5n-3m must not be confused with the upper degree defect 10n-3m.

## Proof

Five distinct representative incident edges in a five-witness imply ordinary degree at least five, hence L is contained in C. Every three-subset of C is already an edge: otherwise saturation of that missing triple and the existing insertion necessity theorem yield a vertex of the triple with a five-witness in the old system. This contradicts actual deficiency. Consequently, for every v in C, the degree of v is at least choose(|C|-1,2). The literal proof injects the two-subsets of C without v into incident edges by adjoining v.

Let l=|L|, and put

    X = sum_{v in L} deg(v),   B = sum_{v in A} (deg(v)-5).

Every active degree is at least five. The degree-sum identity and the partition L,A give the exact equation

    X + 5(n-l) + B = 3m.                              (1)

All terms are nonnegative. In particular, if g=5n-3m is nonnegative, then X+B=5l-g. Since all triples within L are present and l<=4, the established lower bound is

    3m >= 5(n-l)+3 choose(l,3).

For l=0,1,2,3,4, the resulting bounds on g are respectively 0,5,10,12,8. Thus g>=9 forces l=2 or l=3; g>=11 forces l=3. Equation (1) gives X+B<=1 for l=2 and g>=9, X+B<=6 for l=3 and g>=9, and X+B<=4 for l=3 and g>=11.

To prove C=L when g>=9, suppose C contains an additional vertex. If l=2, then |C|>=3 and every vertex in L has degree at least one by the deficient clique, so X>=2, contradicting X+B<=1. If l=3, then |C|>=4 and every vertex in L has degree at least three, so X>=9, contradicting X+B<=6. Thus there are no rank-deficient vertices of degree five or six in this band, and C=L exactly.

Finally, if g>=12, then l=3. The triple L belongs to E, so each of its vertices has degree at least one and X>=3. Equation (1) gives X+B<=3, forcing X=3, B=0, and g=12. Each low vertex therefore has degree one, and its sole incident edge is L. Thus L is isolated. Every active degree is exactly five, and each active vertex has full rank by C=L. This proves the exact structural claim.

## Consequences for the formerly missing small sizes

For (n,m)=(15,22), g=9. There are exactly two or three deficient vertices, all of ordinary degree at most four; if there are two, their degree sum and active excess together are at most one. If there are three, their degree sum and active excess together are at most six.

For (n,m)=(16,23), g=11. There are exactly three deficient vertices, and X+B<=4; they span a triple. Thus each has degree one or two and there is at most one degree unit beyond the isolated-triple/degree-five baseline. These are necessary conditions, not exclusions. Both sizes already have separately compiled explicit constructions.

At the exact lower endpoint with g=12, the result is a necessary structural characterization of the low component and all remaining degrees and ranks; it does not claim that an arbitrary five-regular full-rank remainder is saturated. Nor does it determine all isomorphism types of such remainders.

## Formal evidence

New file: `BergeNearMinimumProfile.lean`. Principal declarations:

* `deficient_complete_nearmin`, `clique_degree_lower_nearmin`;
* `nearmin_degree_budget_identity`, `nearmin_low_count`, `nearmin_deficient_eq_low`;
* `nearmin_two_low_budget`, `nearmin_three_low_budget`, `nearmin_eleven_profile`, `nearmin_twelve_exact_profile`.

The final compilation was performed on CPU1 with one Lean thread and a 75-second timeout, using the existing cached imports. Session 94039 exited 0. Fourteen public declarations report exactly `[propext, Classical.choice, Quot.sound]`. There are two harmless linter warnings for unused section variables. The first attempt exited 1 because of sum normalization and local elaboration errors; the corrected second attempt succeeded. Neither prior modules nor the root were edited or rebuilt.

Source SHA-256: `8bf6d49abc7fc7518c3902cb0ba01789630c9615d4341cb2d10a4ce37717ccee`.

Compiled artifact SHA-256: `7b07360303df069b686af8916fe94b77415b1f3c199070f9ae9e77a534deb889`.

Final log SHA-256: `06581655772fee2604d644db9d078161f330b886a82fa932287abc37c57c8880`.

This is an author verification record, not an independent review or literature-priority claim.
