# Literal canonical root normalization for the two small Berge targets

All statements below are kernel-certified in the five new modules listed
at the end. No solver replay or historical module rebuild was performed.

## Relabeling on Fin n, n>=6

Suppose E is a literal saturated three-uniform hypergraph on Fin n and v
is a maximum-degree vertex of degree 8 or 9. The existing theorem
high_center_exact_spokes gives its shadow N with five elements, and a
family M of missing pairs in N of cardinality 10-degree(E,v).
The old incident edges are precisely insert(v,p) for pairs p in N
outside M. The center is not in its own shadow, so P={v} union N has six
elements.

If M consists of one pair, name its two endpoints a,b. Assign labels
0,1,2 to v,a,b. If there are two missing pairs, high_missing_types says
they intersect in exactly one vertex or are disjoint. In the first
case, write them {a,b},{a,c}, using their unique common vertex a.
The three endpoints are distinct (otherwise the pairs coincide).
Assign labels 0,1,2,3 to v,a,b,c. In the disjoint case write
the pairs {a,b},{c,d}, and assign 0,1,2,3,4 to v,a,b,c,d.
All these labels are injective and their images belong to P.

An injective labeling of the first k of l labels into an l-element
finset extends to an equivalence Fin l with that finset, by
Finset.exists_equiv_extend_of_card_eq. The explicit prefix predicate
used here is i.val<k; on it the map is exactly the given injection.
Apply the extension first with l=6 and target P, then with l=n
and target all of Fin n. This gives an ambient permutation f
in the canonical-to-original direction, with f(0)=v, f({1,...,5})=N,
and f applied to the prescribed missing pair family equal to M.
The three types are indexed by t:Fin3:

| t | Missing pairs | Maximum degree |
|---|---|---:|
| 0 | {1,2} | 9 |
| 1 | {1,2}, {1,3} | 8 |
| 2 | {1,2}, {3,4} | 8 |

No assumption is made about edges among the other vertices. In
particular the extension permutes the entire ambient set, not only
the six local vertices.

Map every edge of E by f inverse, obtaining G. Existing mapGraph
preservation gives saturation and equal cardinality. Direct membership
arguments give incident, degree and shadow transport under any
vertex embedding. Mapping the pair family commutes with its
powersetCard 2, set difference and insertion of the center, so the
literal spokes of G at zero are exactly the canonical spokes of
type t. The shadow at zero is exactly {1,...,5}. Every other
edge avoids zero and belongs to the optional triple universe.
Thus G lies between the fixed canonical spokes and their union
with all triples avoiding zero, with degree cap 9 or 8 as above.
The theorem high_center_root_normalized records the actual
permutation as well as these properties. Applying the existing
small_target_max_high to either target gives small_target_root_normalized.

## Exact finite masks

Use the lexicographic sorted triple lists of the existing worker27
JSON. At n=8 the code function is literally the previously defined
subtree8Codes; at n=9 the new root9Codes has the exact 84-entry
lexicographic list. Its list has no duplicates and all codes are
sorted, so decode is injective. The source correspondence check
compared both lists and all fixed/optional masks against every
one of the six actual JSON rows.

| n | t | fixed I | optional A |
|---|---|---:|---:|
| 8 | 0 | 39374 | 72057594035830784 |
| 8 | 1 | 39372 | 72057594035830784 |
| 8 | 2 | 37326 | 72057594035830784 |
| 9 | 0 | 287630 | 19342813113834066526863360 |
| 9 | 1 | 287628 | 19342813113834066526863360 |
| 9 | 2 | 279438 | 19342813113834066526863360 |

All decoded fixed-mask and optional-mask equalities are proved by
ordinary kernel reduction, using the explicit finite definitions.
No native computation axiom is used. The union of masks decodes to
the union of their graphs.

Given a literal graph G between these two decoded bounds, define
F to be the finite set of indices whose decoded triples belong to G.
The upper inclusion proves indexGraph(codes,F)=G; injectivity of
decoding implies |F|=|G|. The lower inclusion puts every fixed
index in F, and injectivity and the upper inclusion put every
index of F in I OR A. The actual free condition and degree cap of
G therefore give StarFreeModel(codes,cap,m,F). This argument
requires no solver or enumeration of candidate edge sets.

The resulting small_target8_exact_masks and small_target9_exact_masks
theorems have precisely the existential type and exact mask inclusions
needed for the corresponding root obstructions. These are transfer
theorems, not proofs that the six root index models are impossible.
The latter requires the separate RUP/checker or tree certificates.

## Modules and saved verification

All identifiers are in CampaignII.Berge.LocalObstruction.
- BergeRootLabeling.lean: extend_prefix_labels, extend_six_labels,
  extend_named_root.
- BergeRootNormalization.lean: missing_pairs_canonical_labels.
- BergeRootTransport.lean: root_incident_map, root_degree_map,
  root_shadow_map, root_spokes_transport,
  high_center_root_normalized, small_target_root_normalized.
- BergeCanonicalRootMaskBase.lean: root9Codes_inj, root_model_of_literal,
  fixed mask definitions and index union.
- BergeCanonicalRootMasks.lean: the four exact decoded mask equalities,
  small_target8_exact_masks and small_target9_exact_masks.

All five final checks used CPU0, pinned Lean 4.19.0, one thread,
timeout 75 seconds, and cached dependencies. The successful
logs and exits are in formalizacion/verificacion/corte10:
berge-root-labeling-worker23-02 (session71700),
berge-root-normalization-worker23-05 (7535),
berge-root-transport-worker23-02 (80690),
berge-canonical-root-mask-base-worker23-01 (19970),
berge-canonical-root-masks-worker23-02 (92768).
All final exits are 0, all printed axiom sets subsets of
propext, Classical.choice, Quot.sound.
Earlier failed elaborations and the initial combined mask-module
timeout are retained, and superseded by these successful checks.
No sorry, admit, native_decide, prior source edits or paper edits.
