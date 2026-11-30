# Complete proof bundle

The main paper states the unconditional theorem. Its detailed structural
proofs and finite constructive witnesses are part of this bundle. All
files under proofs/ are frozen research notes; some predate the final
closure and describe open obligations at their historical date. The
final status is given by complete-global-proof.md and the two final
Lean declarations, not by an old note's status paragraph.

1. Link-rank formula and elementary bounds: ../main.tex, structural-exclusions.md,
   proofs/berge-rank-defect-local.md, and the literal definitions.
2. Exact six-divisible spectrum: ../main.tex sections 3--4, structural-exclusions.md,
   ../../verification/seeds.json and ../../verification/verify_seeds.py.
3. Sharp residual estimate and positive padding: ../main.tex, proofs/berge-sharp-residual-and-composition.md,
   reduction22-proof.md, ../../verification/composed-rows.json and ../../verification/verify_seeds.py.
4. All small positive rows: ../../verification/small-positive-complete.json contains the actual
   66 edge lists, bounds on deficient vertices and every one of the 285
   recipes. ../../verification/verify_small_positive.py checks each given graph, all its
   missing triples, actual deficiency bounds, union arithmetic and equality
   of the realized list with the formula on these small orders.
5. Necessity at the lower endpoint: proofs/berge-small-exact-minima-worker20.md.
6. High defect reduction: complete-global-proof.md, proofs/berge-first-twenty-defect-band-worker26.md,
   proofs/berge-next-defect-exclusions-worker26.md, and
   proofs/berge-small-order-shadow-constraints-worker26.md.
7. The order-fifteen descent: proofs/berge-fifteen-defect-thirty-formal-worker6.md,
   proofs/berge-fifteen-irregular-nine-worker26.md,
   proofs/berge-fifteen-crossing-exclusion-worker22.md.
8. Order-ten exclusion: proofs/berge-ten-analytic-exclusion-worker22.md.
9. Order-nine exclusions: proofs/berge-nine-analytic-high-worker22.md,
   proofs/berge-nine-analytic-maxseven-worker22.md,
   proofs/berge-nine-seven-formal-worker22.md,
   proofs/berge-nine-twentytwo-analytic.md and
   proofs/berge-nine-eight-analytic-complete.md.
10. Order-eight exclusion: proofs/berge-nine-eight-analytic-complete.md (the
    degree-nine charging specialization), and
    proofs/berge-eight-analytic-exclusion-worker23.md.
11. Literal exact theorem: ../../lean/ contains the pinned local Lean
    source closure, and ../../verification/ contains the saved theorem checks,
    axiom reports, source hashes and independent reviews.

The alternative certified RUP/clique-cover refutation for order eight
is included in the standalone Lean project, not required for the analytic
proof. No failed search or unchecked external computation establishes
any of the negative results. This bundle is an internal manuscript,
not a submitted publication.

Historical paths in frozen proof notes refer to the original campaign. The bundled literal inputs and recipe data are in ../../verification/. Historical bibliography and profile audits are records, not premises of the final theorem.

Terminology note: in the older maximum-seven proof, "deficient" refers to degree below seven, not rank deficiency. Its degree arguments use the former meaning; the main article reserves deficient for rank below five.
