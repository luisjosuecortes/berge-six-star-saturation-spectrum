# Independent audit of the order-nine degree-eight exclusions and exact global spectrum

Worker 22, 30 November 2026. Read-only source and retained-log review of the coordinator's proof chain. No Lean build, proof replay, SAT solver, or hypergraph enumeration was performed. My own earlier degree-nine and degree-seven modules are treated as imported, previously verified lemmas; this is an author-distinct audit of the new degree-eight argument and the global assembly.

## Order nine, maximum degree eight, at least twenty edges

The chain through `BergeNineEightCrossingBudget.lean`, `BergeNineEightExteriorBudget.lean`, `BergeNineEightCharges.lean`, `BergeNineEightSpokeProfile.lean`, `BergeNineEightCover.lean`, and `BergeNineEightComplete.lean` is mathematically consistent.

For a degree-eight center v, the shadow N has five vertices, its closed shadow P has six, and the exterior Q has three. The two omitted pairs in the link of v are either incident or disjoint; there is no third type. The normalization transports the whole hypergraph by an ambient permutation, preserving saturation, actual edge count, incidence, and the degree cap. In the incident pattern the codegrees are 2,3,3,4,4; in the disjoint pattern they are 3,3,3,3,4. The inner shadow defined using only root spokes has size codegree+1. In the incident pattern its unique codegree-two vertex is absent from the inner shadow of either codegree-three vertex. These are local spoke facts, not assumptions on unknown exterior edges. The finite profile check uses only the two canonical root links.

Write A for the neighbors of codegree at least three that are weak or wide, B for the codegree-two neighbors, and L for the strong narrow codegree-three neighbors. The classes are defined by literal filters. A and B are disjoint, and the codegree-three members of A together with L partition the codegree-three neighbors.

The crossing cover is exhaustive:
* Every crossing triple meeting A can be charged to a full incident crossing count.
* If no A member occurs, a codegree-four endpoint cannot occur: it is narrow, and its closed shadow equals P. The remaining internal endpoints lie in B or L. B has at most one member. A crossing through B cannot meet L, because the L endpoint would then have its four distinct inner neighbors, the missing B neighbor, and an exterior neighbor. Thus it has two exterior endpoints and is counted by the special one-P count.
* Otherwise the internal endpoints are in L. Each L vertex has at most one exterior shadow neighbor, so the crossing has precisely two internal endpoints. Two such crossing triples with the same internal pair must have the same third vertex. Hence their number is at most binomial(|L|,2).

The one-P count counts an incident triple only when both of its other vertices are in Q. Full counts may overcount a crossing, which is harmless in an upper bound. The exterior incidence sum is literally the sum of |e intersect Q| over e in E. At most one edge is entirely in Q, and the cover above gives

    sum_Q degree <= 3 + 2 sum_A crossingCount
                         + 2 sum_B oneCount + binomial(|L|,2).

For a weak neighbor, crossings and the root-codegree spokes are disjoint, so crossingCount + codegree <= degree. A strong wide neighbor has its four-core and exceptional pair from the previously established link lemma. The root cannot belong to the exceptional pair because the root codegree is at least two. Consequently all inner shadow vertices belong to the core. For codegree at least three this fills the four-core and gives at most one crossing. For codegree two it occupies at least three of the four core vertices inside P; hence a pair wholly exterior can only be the exceptional pair. A narrow codegree-two neighbor has at most two exterior shadow neighbors and likewise at most one one-P triple. These arguments justify the actual charges

    degree(x)+2 crossingCount(x) <= 8+[codegree(v,x)=3]    (x in A),
    degree(x)+2 oneCount(x) <= 11                          (x in B).

Writing a for the codegree-three count in A, b=|B| and l=|L|, the partition gives either b=0, a+l=4 or b=1, a+l=2. The checked elementary bound a+3b+binomial(l,2)<=6 holds in both cases. Summing the neighbor and exterior budgets, including degree(v)=8, yields sum_V degree<=8+40+3+6=57. This contradicts 3|E|>=60. No gap was found in the cover, pair injection, signs, partition, or constant.

The endpoint theorem `NineEight.degree_eight_impossible` correctly concludes every degree is <=7, under the explicit degree cap eight and edge count at least twenty, for saturated hypergraphs on Fin 9. It does not assume a particular root beforehand: a hypothetical degree-eight vertex is normalized, and the t=0 degree-nine spoke type is excluded by the transported root degree.

## Separate earlier order-nine, defect-at-most-24 argument

I also reviewed `BergeNineTwentyTwoAnalytic.lean`. With c(x)=8-degree(x), the cap-eight and D<=24 give sum c<=6, at least three high vertices, and minimum degree at least two. The high-root shadow cut is 2 degree(v)+sum_R s<=1+sum_N s, because |N|=5, |R|=3 and the exterior vertex has at most two other exterior neighbors. The pointwise inequalities 10<=2s+c and s<=5+c have the stated hypotheses, including weak wide vertices on nine vertices. If a wide vertex lies outside a high root's closed shadow, its contribution s+c>=7 instead of the baseline five violates the cut and six-unit budget. If no wide vertex exists, the ordinary cut likewise contradicts the budget. Thus every high vertex sees every wide vertex. A wide vertex sees at most four high vertices; this yields at least five low vertices and rules out weak vertices using the two extra units per weak vertex. The remaining cut forces at least four wide vertices. At least one is degree seven, since all-wide-degree-six would exceed the cost budget. Its complete four-core contains every high vertex (the exceptional pair has codegree one and therefore consists of low vertices). Each high vertex then sees every wide vertex and every other high vertex: at least 4+3-1=6 neighbors, contradicting shadow size five. This proof is consistent; it is used for (9,22), not misapplied to D=30.

## Assembly and exact scope of the final theorem

`BergeSpectrumNineTwentyExclusion.lean` rules out a degree-ten vertex at (9,20): the isolated alternative has exactly 21 edges; the crossing alternative at most 15+binomial(3,3)=16. The degree-nine, degree-eight, and degree-seven exclusions then apply sequentially. The earlier (9,22) obstruction uses its own D<=24 theorem. The wrappers use actual edge cardinality, not a truncated defect calculation.

There are two completed global proofs in the workspace:
* `BergeFullSpectrum.lean` closes the two remaining obligations by the literal checked (8,19) obstruction using RUP/clique-cover certificates and the analytic (9,20) exclusion.
* `BergeFullSpectrumAnalytic.lean`, the newer proof, substitutes the structural (8,19) exclusion using the degree-nine and cap-eight lemmas. Its statement is identical, with the suffix `_analytic`. The source directly discharges both explicit obligations, and does not import the first full-spectrum module or its nonexistence certificate chain.

The final no-auxiliary-parameter statement, in both variants, is

    ArbitraryRealized n m ↔
      3*m <= 10*n ∧ SpectrumFormula n m (10*n-3*m).

Here ArbitraryRealized means existence of a finite set of distinct triples on Fin n satisfying literal three-uniform Berge-six-star saturation, with exactly m edges. The star predicate requires six distinct leaves, all different from its center, and six distinct incident hyperedges. Saturation quantifies over all missing triples. There is no hidden positivity, connectedness, large-order, residue, or rank hypothesis in this final theorem.

The guard 3*m<=10*n is essential: without it, natural subtraction could falsely report defect zero when the edge bound is exceeded. Both directions explicitly obtain/use the guard to form D+3*m=10*n. This also implies D congruent to n modulo three, equivalently D%3=(n%6)%3. The displayed allowed defect sets need not restate this congruence because it is already enforced by the definition of D. One should never present SpectrumFormula alone for arbitrary independent (n,m,D) without the balance equality.

The positive proof treats orders <=6 via the complete small hypergraph, all multiples of six >=12 via Positive.exact_spectrum_from_two, nonzero residues >=23 via the composed residue tables and bulk theorem, and every intervening nonzero-residue order (7,8,9,10,11,13,14,15,16,17,19,20,21,22) via literal seed-based positive tables. The finite arithmetic checks use only the allowed edge-number ranges, whose endpoints follow from the defect equality. The necessity proof obtains the lower endpoint 5*n<=3*m+12 from the degree-count lower bound for n>=7. For a nonzero residue it first excludes all forbidden defects through D=20 by the exact first-twenty theorem. Above 20 the only remaining forbidden congruent classes are (r,D)=(2,23),(3,21),(3,24),(3,30),(4,22),(4,25),(5,23). These exactly match SpectrumOpenHigh. The sharp residual reduction preserves defect and n modulo six and has 7*n0<=5*D. The list of thirteen target pairs follows from this inequality, excluding tiny complete residuals; the subsequent descents and local exclusions leave exactly the two obligations discharged by each full-spectrum module. I found no missing residue class or endpoint.

## Empty, tiny, and low-end exceptions

For n<=6 the complete three-uniform hypergraph is star-free because six distinct leaves plus a center require at least seven vertices. Every missing triple would still be star-free if inserted, so saturation requires completeness. Conversely the complete hypergraph is vacuously saturated. This includes Fin 0, where there is no center and no triple. Both the positive and negative source branches correctly cover these cases.

The exact permitted m values for n=0,...,6 are respectively 0,0,0,1,4,10,20; the corresponding D values are 0,10,20,27,28,20,0. The main formula handles these by its separate n<=6 branch, not by applying the general lower-band condition. Independently evaluating the arithmetic formula (not enumerating hypergraphs) gives:

| n | m allowed |
|---|---|
| 7 | 10 through 17, or 20 |
| 8 | 11 through 18, or 20 |
| 9 | 12 through 19, or 21 |
| 10 | 13 through 24 |
| 11 | 15 through 28, or 30 |
| 12 | 16 through 31, or 33, or 40 |

The only extra low exceptions in the general formula are (7,8),(7,9),(8,10),(9,11), matching the four literal exclusions in BergeSpectrumLocalExclusions. They are excluded only at their indicated orders, not throughout their residue class. The general upper condition at residue zero agrees with the prior exact multiples-of-six theorem: for n=6q>=12 the interval 10q-4<=m<=20q-9 and isolated sizes 20q-7,20q become respectively the lower bound and D>=27, D=21, D=0.

## Retained verification and limitations

Read final successful exit/log pairs in formalizacion/verificacion/corte11 for:
- berge-nine-eight-crossing-budget-02, berge-nine-eight-exterior-budget-02, berge-nine-eight-charges-01, berge-nine-eight-spoke-profile-02, berge-nine-eight-complete-02;
- berge-nine-twentytwo-analytic-03, berge-spectrum-nine-twenty-exclusion-01, bergespectrumeightexclusion-01;
- berge-spectrum-four-obligations-01, berge-spectrum-three-obligations-01, berge-spectrum-two-obligations-01;
- bergefullspectrum-01, berge-eight-analytic-high-01, berge-full-spectrum-analytic-01.

The separate crossing-cover final pair is corte10/berge-nine-eight-cover-worker21-02. The positive/global-reduction/five-obligation final pairs in corte10 are bergespectrumformulapositive-04, bergeglobalspectrumreduction-05 and berge-spectrum-five-obligations-01. The final structural order-eight component logs in corte10 are berge-eight-analytic-cut-worker23-01, berge-eight-analytic-core-worker23-02, berge-eight-analytic-core-charge-worker23-02, berge-eight-analytic-weak-worker23-02, and berge-eight-analytic-complete-worker23-02. All these retained exit records are zero; the inspected axiom reports list only propext, Classical.choice, Quot.sound. The final #check output displays the exact unconditional theorem types above.

Static source-import traversal found 305 CampaignII modules in the original proof closure and 190 in the analytic proof closure. No local olean was absent or older than its corresponding source in either closure at review time. The analytic closure has none of the RUP, clique-root, forbidden-CNF, counter, mask, or N8T0 certificate-search modules found in the original closure. This is a source/dependency inspection, not a replay of compilation or a new kernel audit. It supports the claim that the second proof needs no SAT or exhaustive hypergraph nonexistence certificate; the positive direction still uses checked finite constructions and arithmetic tables, and small fixed link-type arithmetic is present in the analytic negative argument.

Verdict: pass for the reviewed max-eight chain and the final theorem correspondence. No substantive mismatch found in n=0,...,6, defect congruence, low exceptions or all-orders scope. This audit does not independently re-derive all 190 transitive analytic dependencies or establish bibliographic novelty. Prefer the newer analytic theorem when claiming structural negative proofs, and retain the precise guard or defect balance in any paper statement.
