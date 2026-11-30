# Small-target high-link reduction and chunked certificate audit (worker 21)

## Exact new formal reduction

Let E be a finite simple saturated Berge-six-star-free triple system.
Consider either (n,m)=(8,19) or (9,22), with n the vertex count and m the edge count.

The degree cap ten is already certified. If a degree-ten center has isolated
closed shadow neighborhood, the existing small-isolated-ten theorem gives
m = 20 + choose(n-6,3), hence m=20 or 21, contrary to the respective
target. Otherwise the existing crossing-ten edge bound gives
m <= 15 + choose(n-6,3), hence m<=15 or 16, again impossible.
Therefore all degrees are at most nine. They cannot all be at most seven:
3m=57>56 for n=8, and 3m=66>63 for n=9. A maximum center v thus has degree
d equal to eight or nine. Its shadow N has exactly five vertices by the
certified incidence-cover theorem.

The literal link L = {e.erase(v) : e in incident(E,v)} is a subset of
the ten pairs on N, with |L|=d: erasing v is injective on edges through v,
since inserting v recovers each edge. Define M = pairs(N) \ L. Then
|M|=10-d and L=pairs(N)\M. The forced incident edges are exactly
I = {insert(v,p) : p in pairs(N)\M}. Every other edge belongs to A,
the family of triples avoiding v. Thus I ⊆ E ⊆ I ∪ A, I∩A=∅,
|A|=choose(n-1,3), which is 35 or 56. There is no unconstrained edge
through v left in this reduction.

If d=9, M consists of one pair. If d=8, M consists of two distinct
pairs. Their intersection has size zero or one, since intersection
size two would make the pairs equal. These are exactly the three
local high-link patterns used in the certificate generator.

The additional relabeling to the stored root masks is elementary and
exact, but is not newly kernel-formalized here. Assign v label 0.
For one missing pair assign its endpoints labels 1,2, and map the other
three neighbors bijectively to 3,4,5. For two intersecting pairs assign
their common vertex label 1 and their two other endpoints labels 2,3;
map the remaining two neighbors to 4,5. For two disjoint pairs assign
the endpoints of one pair labels 1,2 and those of the other labels 3,4;
assign the remaining neighbor label 5. In all cases assign the exterior
vertices bijectively to 6,...,n-1. These choices give a bijection of
the whole vertex set, preserving cardinality, degrees, and literal
Berge witnesses in both directions. The three standardized masks are
therefore exhaustive, not selected examples. The mask order is the
lexicographic list of all sorted triples on Fin n. The optional mask
contains all triples with no 0, and the included mask contains exactly
the designated spokes. This establishes the exact algorithm reduction
without an assumption on the external search oracle.

The five new public declarations in BergeSmallTargetBlockReduction.lean
are small_target_degree_le_nine, small_target_max_high,
high_center_exact_spokes, high_missing_types, small_target_fixed_block.
All five were individually certified with Lean 4.19.0, CPU4, one thread,
timeout75, final exit0; each axiom set is [propext, Classical.choice,
Quot.sound]. The first attempt had three local definitional rewrite
errors, corrected in the second. This is a reduction theorem, not the
full impossibility theorem.

## Compositional checker

The new BergeLocalObstructionChunks.lean defines Excluded at a literal
index state (I,A), with the same StarFreeModel and exact inclusion
invariant as worker27's BergeLocalBlockObstruction.lean. Its
excluded_of_tree packages an already checked subtree into this semantic
claim. Its excluded_split composes two semantic exclusions, allowing
the parent to have its own independently checked compact rule array.

Precisely, if pruning the optional set A by checked forbidden masks
gives B, then every potential model F lies between I and I OR B.
Split at index i<N. If i belongs to F, the include child has state
(I OR 2^i, B without i); otherwise the exclude child has state
(I, B without i). The already checked prune_sound and bit membership
identities justify these two cases; the assumed exclusion of the
corresponding child yields False. The rule tables of the children do
not have to be globally identical or share indices. excluded_literal
converts the semantic root exclusion to an actual hypergraph assertion
by taking the inverse image of the decoded edge set, using decoder
injectivity and the upper inclusion. No external bit pattern is a premise.

All three new public declarations were certified on CPU4, -j1, timeout75,
exit0, with exactly [propext, Classical.choice, Quot.sound]. An initial
import-name typo (exit1) was corrected without changing any dependency.

## Certificate inventory and bounded verification

The deterministic script experimentos/corte10/berge-local-chunks-worker21.py
reads the frozen worker27 JSON and partitions its existing trees without
any new graph search. It checks the exact order-eight code universe
against the previously certified subtree8CodesList. At each internal node
it computes the post-pruning state, then both child states using bit
removal/inclusion. It compacts the referenced rule indices locally. A
frontier subtree has at most 79 tree nodes and 70 distinct referenced
rules; each emitted module contains at most 150 tree nodes and 85 local
rule entries. Postorder module dependencies preserve the semantic
children. The generated root theorem has exactly the original root I,A.

| n=8,m=19 case | cap | root I | root A | original tree nodes | distinct rules | frontier subtrees | skeleton joins | modules | remapped rule entries |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| one missing pair | 9 | 39374 | 72057594035830784 | 769 | 622 | 32 | 31 | 19 | 1145 |
| two adjacent pairs | 8 | 39372 | 72057594035830784 | 1089 | 967 | 68 | 67 | 37 | 2422 |
| two disjoint pairs | 8 | 37326 | 72057594035830784 | 1829 | 1354 | 150 | 149 | 70 | 4717 |

The module count is 126; total tree nodes 3687. The generator exited
normally (exit0). Its manifest records each source SHA-256, exact
included/optional masks at every frontier and join, and module node/rule
counts. Local rule entries can exceed globally distinct rules because of
intentional compact-array duplication. The manifest is not a proof of
the checks; each emitted rule and tree equality must pass Lean.

Five modules, BergeLocalN8T0Chunk00 through BergeLocalN8T0Chunk04, were
compiled individually with exit0. They cover 474 original tree nodes
and 289 compact local rule entries, with sixteen semantic exclusion
declarations w21N8T0Node0 through w21N8T0Node15. The import-only audit
BergeLocalN8PartialAuditWorker21.lean prints each declaration's exact
axiom dependencies: all sixteen use only propext, Classical.choice,
Quot.sound; exit0. No existing subtree or historic successful build was
replayed. These are actual local exclusion theorems, but the 474 node
count is a workload measure, not a fraction of all potential graphs.

The continuation batch was deliberately stopped while attempting chunk05
because the 126-module verification would be impractical in this bounded
round. The batch exit is 143 (termination by request), not a successful
root check or a proof failure. No running batch remains. The 121
unverified generated sources were moved outside CampaignII into
experimentos/corte10/berge-local-chunks-worker21-unverified. Their
hashes and original module names are recorded; only five checked
concrete chunk modules remain in CampaignII. No root import was changed.

The root of the first case is node62, so none of the three complete
order-eight roots is certified here. To complete the order-eight
exclusion, restore the remaining modules from the quarantined directory
in manifest order, compile each once with CPU4/-j1/timeout75, confirm
each final root's literal impossibility theorem and its axioms, and
formalize the relabeling bridge above. Do not equate generated
certificates, local subtree proofs, or independent conventional
negative computations with a full kernel root result.

## Independent audit of worker27's note

Reviewed the full proof note berge-defect23-r2-defect24-r3-obstructions-worker27.md,
both its small-order reduction and larger-order structural arguments,
and the generic checker source. The finite branching is exhaustive:
each pruning step excludes a literal monotone obstruction, each split
branches on actual presence/absence, and every terminal leaf has
strictly fewer available edges than the target. The checker does not
trust the DSU link-rank or augmenting-path heuristic. The corrected
proof of small target cap9 in the new module is shorter than the
previous equality-at-crossing argument, using the existing crossing
edge bound.

The larger-order arithmetic in Section 3 is sound on its stated
hypotheses: the nested threshold counts and weighted wide-neighbor
capacity yield the exceptional order-fourteen degree profile exactly;
its weak center's two degree-nine neighbors demand at least six
codegree incidences, whereas the compulsory all-low triple leaves only
four other incident edges, at most one of which can meet both high
neighbors. The minimum-six argument uses disjoint regular blocks and
each port's at-most-one extra edge, so any remaining exterior vertex
has at most four port-touching edges and at most one purely exterior
edge at orders fourteen/fifteen. The arbitrary-order reduction
preserves defect and residue. This conventional audit found no
logical gap in the stated argument. It does not independently repeat
the six exact searches or certify their uncompiled roots.

## Reproducibility

New source/log paths:
- formalizacion/CampaignII/BergeSmallTargetBlockReduction.lean
- formalizacion/CampaignII/BergeLocalObstructionChunks.lean
- formalizacion/CampaignII/BergeLocalN8T0Chunk00.lean through Chunk04.lean
- formalizacion/verificacion/corte10/berge-local-chunks-assembly-worker21-02.log/.exit
- formalizacion/verificacion/corte10/berge-small-target-block-reduction-worker21-02.log/.exit
- formalizacion/verificacion/corte10/berge-local-n8t0-chunk00-worker21.log/.exit through chunk04
- formalizacion/verificacion/corte10/BergeLocalN8PartialAuditWorker21.lean
- formalizacion/verificacion/corte10/berge-local-n8-partial-audit-worker21.log/.exit
- experimentos/corte10/berge-local-chunks-worker21.py
- experimentos/corte10/berge-local-chunks-worker21.json
- experimentos/corte10/berge-local-chunks-worker21-validation.json

SHA-256:
- frozen worker27 tree JSON: f91e092d34cad97f332e7fedb5be1a4c8c0953b2dec8292139f4ac47153340d3
- generic worker27 checker: b864c3621975bde344d79cec0b30cb35ad40b1b2f4e801fd8c6d626f24ba90ae
- chunk assembly: 021cc672665902188008cdbd8b8ba0a83f210181de173446f439d01ec86f7f6c
- small target reduction: 8e5fa51b3a16a8464f2a176ba65f217873e82b258888ada0ef1ba79c83fe2d34
- generator: d01fcc3e01f260bfd9367daa45ae7c77d584daff7f53aeb25c7e8d1ad706775b
- manifest: e5771513a5bb1d409ba0fbaf5ef5d6190431f4d6fee2d1ab56ae3d271f53852b
- verification inventory: 97f7d32c6902e008a2a060446cbe2d1fc8ed0eff619a32561f9e74e1b880f406
