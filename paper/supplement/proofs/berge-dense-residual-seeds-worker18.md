# Dense residual seeds for the nonzero order residues of Berge six-star saturation

## Scope and output

This is a positive-construction result at specific finite orders, not an
upper-end exclusion or an exhaustive classification. It uses the literal
simple three-uniform Berge-K_{1,6}-saturation predicate, and the exact
arbitrary-order padding/reduction theorem in BergeArbitraryOrderReduction.
Let m be the edge count, n the order, D=10n-3m the total degree defect,
and d the number of vertices without a literal five-witness. These two
notions of defect/deficiency are distinct.

The new targeted construction and independent exact matching tests concern
orders 7,8,9,10,11,13,14,15,16,17. Every selected graph has degree at most
nine at every vertex, and hence no isolated complete six-block. In particular
these are literal residual seeds, not merely a padded old six-divisible
seed. We neither assert that they have maximum possible size on their
orders, nor that their orders are minimal for their defect/residue pairs.

## 1. New structural construction at (n,m)=(10,22)

Let the four core vertices be 0,1,2,3 and let ports be 4,5. Include all
four triples on the core and all triples with one port and two core
vertices. This is the six-vertex A block of the prior campaign (16 edges).
On the remaining four vertices 6,7,8,9 include their complete triple
system (four edges). Add exactly the two triples

    {4,6,7}, {5,8,9}.

The total is 22. This is a direct new placement of an existing gadget,
not a rerun of the historical six-divisible seed recipe.

The core links are K5 minus the edge joining the ports, so they have
rank five. Each port link is K4 disjoint union K2, also of rank five.
At each of the four exterior vertices the link is the triangle on its
three exterior neighbors with one pendant edge to a port. Its incidence
rank is four. Thus no six-star exists and the exact deficient set is
{6,7,8,9}.

Every missing triple is saturating:
- If it contains a core vertex and a vertex outside the A block, the
  core vertex has five distinct old leaves and a new shadow neighbor.
- If it is internal to the A block, it must contain both ports and one
  core vertex. One port can use the other port, not an old neighbor,
  as its sixth leaf.
- Every triple on the four exterior vertices is already present.
- The remaining missing triples contain one or both ports and at least
  one exterior vertex, but no core vertex. With both ports present, one
  port has the other as a new leaf. With exactly one port, the two
  exterior vertices either form the already present exterior pair at
  that port, or at least one is a new shadow neighbor.

Appending the new edge with that unused leaf to the full-rank witness
gives a literal six-star. This verifies all cases. The four deficient
vertices cause no obstruction internally because all four of their
triples are already present. The degree cap is nine. The exact total
degree defect is D=100-3*22=34, of order residue 4.

The Lean declaration dense_residue_seed_10_22 certifies this graph
independently of the above hand argument.

## 2. New full-rank order-11 seed at size 22 (defect 44)

The targeted search found the following explicit edge list:

    034 056 058 05a 068 06a 08a
    124 127 129 149 179 17a 234
    239 346 379 568 56a 578 58a 68a

Here a denotes vertex 10 and each three-character token is one unordered
triple of distinct vertices. The exact numeric certificate contains the
same 22 sorted triples, vertex-local covers, and five-witness lists.
Every vertex has rank exactly five and every degree is at most nine.
The size, full rank, and literal saturation are checked by
dense_residue_seed_11_22, whose type is DenseResidueSeed 11 22 0.

This supplies the requested defect-44 seed of residue 5. It can be used
as a full-rank summand; it is not merely a saturated graph with unknown
rank status. The exact targeted search additionally tried (9,20) and
(15,40), both of defect 30 in residue 3, without finding a witness in
the specified trial budget. That negative search outcome is not an
exclusion proof.

## 3. The kernel-checkable certificate and exact rank status

The existing LeafCertificate.Data consists of sorted triple codes,
a set/list of cover leaves and exceptional incident edges at each
vertex, literal five-witnesses, and a list of blocked leaves at each
vertex. Its five existing Boolean checks establish uniformity,
star-freeness, all supplied witnesses, leaf avoidance, and that every
triple whose six ordered vertex pairs are blocked is already an edge.
The pre-existing soundness theorem therefore establishes literal
saturation. The search algorithm is not a trusted premise.

New module BergeDenseResidueCertificate strengthens this approach.
For each vertex v the statusCheck verifies an upper bound of nine on
the number of incident edge codes. For a prescribed deficient set Dv,
it also checks that the cover has total list length at most four at
each v in Dv, and that the checked five-witness list is nonempty at
every v outside Dv.

Here is why the small-cover test proves actual deficiency, not simply
failure of a witness-search routine. Suppose a five-witness exists
at v. Map each of its five indices to the leaf in the leaf-cover
when that leaf lies in the cover, and otherwise to the incident edge
in the exceptional-edge cover. The local cover property ensures that
this map lands in the disjoint sum of the two cover sets. It is
injective: equality of leaf values contradicts distinct leaves unless
the indices agree, equality of edge values similarly uses distinct
representative edges, and the disjoint-sum tags separate the two cases.
Thus five distinct indices inject into a set of size at most four,
a contradiction. The map to the literal incidence cover is justified
by the original BlockNumeric.coverCheck; list lengths dominate the
corresponding finite-set cardinalities.

Conversely any nonempty checked witness list at v proves FullRankAt
at v by BlockNumeric.Witness.five_sound. These two directions give
the exact equality deficientVertices c.graph = Dv, so the deficiency
count is exactly Dv.card. It is not only an upper bound on deficiency.
The numeric degree test is also sound: every literal incident edge
has a code in the filtered list of codes containing v. Consequently
its finite-set cardinality is bounded by that list length.

The theorem DenseResidue.status_sound proves both facts. The
main wrapper dense_residue_seed_of_checked yields

    DenseResidueSeed n m d :=
      exists E : Hypergraph (Fin n),
        BergeSixStarSaturated E and E.card=m and
        deficientCount E=d and (forall v, degree E v<=9).

The theorem uses the existing injectivity of sorted triple decoding
to transport the exact code-set cardinality. The extractors

    DenseResidueSeed.realized
    DenseResidueSeed.full

give ArbitraryRealized n m, and a saturated full-rank witness of the
same size when d=0, respectively. Because a complete six-block has
degree ten at each of its vertices, the last conjunct of the new
predicate excludes any such isolated block. The order and defect
therefore satisfy the intended residual-core interpretation.

All computations in the new certificates use kernel evaluation
(rfl or decide), with the existing finite certificate soundness
proofs and the new exact status theorem. No native_decide, unchecked
oracle, or new axiom is used.

## 4. Search and exact-check methodology

The new C++ dense-residual search performs 2,200 trials at each of
the ten orders with seed 180601. It grows star-free graphs by a
union-find link-rank update and monotone greedy completion, starting
from partially planted dense cliques or small deletions of previous
nearby dense candidates. This is a positive search, not a search
over all hypergraphs. The selected records are the three largest
distinct residual edge counts observed at each order plus a best
observed full-rank record when not among those three. Among records
at a given size the search prefers fewer deficient vertices.
The output is independently checked by direct incidence-bipartite
augmenting-path matching, for every old vertex and every possible
missing triple. Degree-ten isolated blocks are excluded.

The separate targeted script uses seed 180610, the explicit A+K4
construction, and an objective prioritizing the target edge count
instead of maximizing density. Its bounded trial counts are 3,000
at order 11, 32,000 at order 9, and 18,000 at order 15, with early
termination on a target witness as in the code. It does not replay
the initial search or another worker's minimal-pad search.

A separate Python emitter constructs minimum incidence covers
by alternating-path reachability and five-witnesses by exact
augmenting-path matching, explicitly excluding candidate leaves
to obtain a small avoidance family. It independently checks each
new graph's covers, maximum degree, five-witnesses, rank count,
and all missing triples by literal incidence matching. It reads
only the two new logs. The numeric Lean checks provide the final
kernel proof, independently of the search and emitter algorithms.
The historical leaf-certificate generation recipe was read, not run.

## 5. Consequences of padding

For every certified seed (n,m,d) and natural c, the existing
arbitrary_realized_pad_six theorem applied to its .realized extractor
gives a saturated graph on n+6c vertices with m+20c edges. Its total
degree defect is still 10n-3m, so every new positive seed covers the
whole corresponding eventual order residue. Full-rank seeds also
satisfy the hypothesis of arbitrary_realized_add_full; this permits
combining them with arbitrary saturated bases. Non-full-rank seeds
must not be composed with arbitrary other non-full-rank seeds without
checking the existing union criterion.

For example the two targeted results give

    ArbitraryRealized (10+6c) (22+20c)  (D=34, residue 4)
    ArbitraryRealized (11+6c) (22+20c)  (D=44, residue 5).

No negative classification or complete arbitrary-order spectrum
is asserted in this note. The separate upper-structure and bulk
workers handle the remaining exclusions and integration.

## 6. Exact records and verification

New search sources and data:
- experimentos/corte10/berge-dense-residual-worker18.cpp, .log, .exit
- experimentos/corte10/berge-targeted-gaps-worker18.cpp, .log, .exit
- experimentos/corte10/berge-dense-residual-worker18-emit.py, .log, .exit
- experimentos/corte10/berge-dense-residual-worker18-layout.py

The two C++ search/check runs and the new Python emitter exited zero.
The layout script records the split of the combined new module and
the generation of the targeted pair. It is provided for clean-tree
reproduction; it was not used to regenerate existing certificates.
The initial single 95,556-byte combined new module exceeded the
specified 75-second timeout (exit 124); it was split by order without
altering its certificate payloads. No earlier module or historical
certificate was built again. Only new source modules and the new
compiled artifacts are involved; no root import or Mathlib rebuild.

The helper and both targeted seeds were individually verified with
pinned Lean 4.19.0, CPU 0, -j1, timeout 75 seconds. Their logs are
verificacion/corte10/berge-dense-residue-helper-01.{log,exit} and
verificacion/corte10/berge-dense-residue-target-gaps-01.{log,exit}.
The order-specific checks use the same command pattern, changing
only the new module name and log stem. The final inventory below
records only completed checks, not search candidates as theorems.

### Final certified inventory

All 33 seed declarations passed. The entries in parentheses are the **exact number of rank-deficient vertices**, not total degree defect. Each individual certificate additionally proves the maximum degree bound nine.

| Order | Edge counts (deficient count) |
|---:|---|
| 7 | 15 (0), 16 (1), 17 (1) |
| 8 | 16 (0), 17 (2), 18 (2) |
| 9 | 17 (0), 18 (1), 19 (3) |
| 10 | 20 (0), 21 (0), 22 (4), 23 (1) |
| 11 | 22 (0), 26 (0), 27 (4), 28 (1) |
| 13 | 32 (1), 33 (0), 34 (1) |
| 14 | 32 (0), 34 (1), 35 (2), 36 (2) |
| 15 | 33 (0), 34 (3), 35 (0) |
| 16 | 38 (0), 39 (3), 40 (0) |
| 17 | 43 (0), 44 (3), 45 (0) |

There are 15 full-rank seeds. All 33 printed seed axiom reports contain exactly the standard axioms propext, Classical.choice and Quot.sound. The initial combined module and the original four-seed order-14 group hit the prescribed 75-second timeout (exit 124). Splitting the new order-14 certificates into 14A and 14B yielded successful individual checks; the new 14 import and full aggregate import both exited 0.

Final import: `CampaignII.BergeDenseResidueSeeds`. All per-order and target certificates are individually compiled and included. The new helper, final source modules, compiled artifacts, successful logs and experiment records have recorded SHA-256 checksums in `formalizacion/verificacion/corte10/berge-dense-residue-worker18.sha256`. No root edit or old compilation was performed.
