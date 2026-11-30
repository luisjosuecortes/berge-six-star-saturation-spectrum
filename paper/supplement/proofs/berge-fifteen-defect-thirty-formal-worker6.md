# Fifteen-vertex defect-thirty residual: checked block obstructions

Worker 6, Corte10. New modules only. CPU4, one Lean thread, timeout75 per check, using cached imports and Lean 4.19.0. Both final module runs exited zero. No root edits, old rebuilds, or external computation.

## Checked declarations

`CampaignII/BergeFifteenDefectThirty.lean`:

- `two_regular_blocks_exterior_degree_bound`: if two regular six-blocks are disjoint, any vertex exterior to both has degree at most choose(|V|-13,2)+4. Each incident triple is either entirely in the exterior (count its other two vertices) or is one of at most four exterior port triples. No core vertex can occur in an exterior triple because its closed neighborhood is locked.
- `fifteen_two_regular_blocks_impossible`: for a saturated system of order fifteen and total defect at most thirty, two disjoint regular six-blocks are impossible. Three exterior vertices have degree at most five by the previous lemma, so their defect is at least fifteen; the two blocks contribute at least twenty. The disjoint defect sum gives a contradiction.

`CampaignII/BergeFifteenSingleBlock.lean`:

- `nine_region_eight_cut_impossible`: let Q contain nine vertices in a uniform star-free system, and assume every vertex in Q has restricted shadow size between four and five. A degree-eight vertex v in Q whose entire shadow lies in Q is impossible. Its five neighbors N leave three other vertices R in Q. For x in N the codegree(v,x) plus its shadow adjacency count into R is at most four, since x also sees v and its restricted shadow size is at most five. Summing codegrees gives sixteen, hence the N--R shadow cut is at most four. Conversely each y in R sees at least four vertices in Q, cannot see v, and can see at most two other R vertices. It has at least two neighbors in N. Symmetry of the shadow cut gives at least six edges, a contradiction.
- `regular_block_exterior_restricted_degree`: outside a regular block, degree(x) is at most choose(|shadow(x) intersect Q|,2)+2, where Q is the exterior. This counts the genuine restricted shadow and the at most two port triples.
- `fifteen_regular_block_no_exterior_nine_impossible`: for a saturated system of order fifteen and total defect at most thirty, a regular six-block with every exterior degree at most eight is impossible. Its defect is at least ten and Q has nine vertices, so all exterior degrees are at least six and at most two exterior vertices have degree <=7. The preceding degree bound gives restricted shadow size >=4. If some x has restricted shadow size >=6 then it is wide and has degree six or seven, so its actual shadow is exactly six vertices from the wide-link classification K4 or K4-e plus a disjoint pair. Its entire shadow lies in Q. Its exceptional pair has codegree one and both endpoints are low, giving three low vertices in Q including x, a contradiction. Therefore every restricted shadow size is <=5. Some exterior vertex has degree eight and cannot see the regular block. Apply the nine-region cut lemma. This is a simpler symbolic proof than separating the one- and two-used-port cases in the earlier conventional note.

Together, the two regular-block exclusion theorems prove the obstruction whenever at least one degree-nine vertex exists and every degree-nine vertex belongs to a regular block: choose a block; any exterior nine would give a distinct disjoint block, while if none exists the single-block theorem applies. This composition is described mathematically here, not a separately compiled declaration.

## Remaining gap

The full fifteen-vertex exclusion with maximum degree nine is not yet kernel-certified. The conventional proof in `berge-defect-25-30-residue-exclusions-worker6.md` still needs the irregular-nine case split at excess defect fifteen, including the locality of the regular-block lemma for nine-vertices with no weak wide neighbor, and the elementary handshake contradiction in the no-nine profile (then all degrees are eight and shadow degrees five on fifteen vertices). No unconditional exclusion or arbitrary-order spectrum integration is claimed from these modules alone.

## Verification

Final host session 32459, `berge-fifteen-defect-thirty-worker6-01.log/.exit`: exit 0; two declarations with axioms [propext, Classical.choice, Quot.sound].

Final host session 90392, `berge-fifteen-single-block-worker6-02.log/.exit`: exit 0; three declarations with exactly those standard axioms. The unused Fintype warning for the nine-region lemma is harmless. First single-block check 16407 had an elaboration failure on the local filter cardinality and existential contradiction syntax; retained its log but corrected both in the final source. No failed source or sorryAx proof is treated as certified.

The final source, olean, successful log and exit hashes are in `formalizacion/verificacion/corte10/berge-fifteen-worker6.sha256`. All prior files and root modules preserved. At the coordinator's instruction the bounded attempt ended after these successful checks, without further builds.

