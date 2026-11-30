# Exact constructive coverage at all six-divisible orders

This replaces the positive-coverage argument with threshold 86, not the already certified exclusion theorems. Finite seed existence is certified by the existing Lean files listed below; this is a conventional proof with an explicit finite-certificate dependency, not a re-enumeration.

Let R(q,m) mean that a simple 3-uniform Berge-six-star-saturated hypergraph of order 6q and size m exists. Call a vertex full if its incidence matching rank is five. A Berge star at a vertex is a matching between its incident triples and distinct other vertices contained in those triples. Consequently inserting a triple meeting a full vertex and containing a new neighbor of that vertex creates a six-star: append the new triple and new neighbor to the matching. In a disjoint union a star before insertion is entirely in one component. A missing triple within a summand is handled by its saturation, whereas a mixed triple with a full center is handled by the preceding matching extension. Hence a saturated summand can be padded by a saturated all-full summand. More generally any finite disjoint union of saturated summands with at most two non-full vertices in total is saturated: every mixed triple contains a full vertex, and each vertex of a mixed triple has a neighbor outside its summand. No unrestricted union closure is used.

The complete 3-graph on six vertices is saturated vacuously, free because each center has only five other vertices, and full because the five edges of a cycle in its link K5 give five distinct representatives (assign each edge its initial vertex in a cyclic orientation). Thus R(p,m) implies R(p+c,m+20c) for every nonnegative integer c. For a second padding block use the existing 12-vertex 5-regular linear triple system (SparsePadSeed, proved in BergeSparsePadding). Each vertex has five incident triples with pairwise disjoint pairs of other vertices; choose one representative from each. There is no six-star by degree. For any missing triple choose any center and another vertex u in it. If u is a new neighbor, append it; otherwise the unique old triple containing the center and u has another endpoint w, and one can choose w in that old triple's representative matching, leaving u unused. This gives saturation. Its edge count is 12*5/3=20. Padding with it maps R(p,m) to R(p+2,m+20).

## Finite seed obligations and their use

The existing kernel-certified BottomSeeds family states R(s_b,10s_b-4+b) and R(s_b+1,10(s_b+1)-4+b) for each b=0,...,9, where s_b=3 for b<=3 and s_b=4 otherwise. See BergeBottomSeeds and its imported individual seed modules. The existing UpperSeeds family supplies R(5,100-d) for 9<=d<=30 except d=9,11,12; the latter and d=7 are obtained from the historical order-12 seeds of sizes 31,29,28,33 by three complete-six pads. All finite obligations are explicit existing proof declarations; their literal hypergraphs and certificates remain part of the reproducibility supplement.

For each b, every p>=s_b is uniquely s_b+e+2a with e in {0,1} and a>=0. Use the appropriate seed and a sparse pads to obtain R(p,10p-4+b). This proves the bottom coverage without a large-order threshold.

For q>=5 and 10q-4<=m<=20q-9, put d=20q-m. If d<=30, use the corresponding order-30 seed and q-5 complete pads. If d>=31, write m-(10q-4)=10c+b by Euclidean division, 0<=b<=9. Then d=10(q-c)+4-b. Put p=q-c. Since d>=31, 10p>=27+b, so p>=3; if b>=4, 10p>=31, hence p>=4. Thus p>=s_b, including the borderline d=31. The bottom coverage at p gives 10p-4+b edges, and c complete pads give 10p-4+b+20c=10q-4+b+10c=m. Deficit 7 follows from the old seed; deficit zero follows from complete blocks. This proves uniform coverage of the entire required interval, not only coverage of each fixed deficit at sufficiently large order.

## Small orders

At q=2 the old sizes are 20,28,29,31,33,40. Existing BergeSmallSeed12_* modules supply 16,17,18,19,21,22,23,24,25,26,27,30. Together these are precisely 16 through 31,33,40. At q=3 the bottom seeds supply 26 through 29, the six BergeSmallSeed18_* modules supply 30 through 35, and complete-six padding of the q=2 spectrum supplies 36 through 51,53,60. At q=4 bottom seeds supply 36 through 45; padding the q=3 spectrum supplies 46 through 71,73,80. At q=0 only the empty hypergraph exists; at q=1 any triple insertion still leaves at most five possible distinct leaves at any center, so saturation forces every triple and size 20.

Combining this positive proof with the independently established necessary bound and exclusions (BergeExactSpectrum.spectrum_necessary in namespace CampaignII.Berge.Positive, ultimately using six_divisible_lower, six_divisible_upper, first_six_deficits_zero and deficit_eight_impossible) yields the exact spectrum at every multiple of six. The negative structural proofs are not reproduced here; the manuscript must include them in full or identify an explicit proof supplement. The previous threshold 86 is no longer needed. No new mathematical claim about the existence of seeds, no fresh certificate computation, and no new Lean verification are made in this reconstruction.

The finite certificate sufficiency argument is now explicit in the manuscript: a negative matching test at every center excludes a literal six-star, and a five-witness with an unused leaf of each missing triple extends to a literal six-star. The converse follows by deleting the inserted triple and its assigned leaf. This validates the certificate scheme for all finite orders, including orders with no missing triples; it does not regenerate the historical seed tables.


The padding criterion for arbitrary finite families has now been proved
for literal dependent-sum hypergraphs in BergeUnionIndexed.lean.
In particular any collection of saturated full-rank pads can be adjoined
to a single saturated component; no assumption of closure of arbitrary
unions is needed. This does not change the existing seed certificates or
the all-orders spectrum theorem.
