# All-order reduction to at most 22 vertices

## Statement and exact scope

Write R(n,m) for the existence of a simple saturated three-uniform Berge-K_{1,6}-free hypergraph on n vertices with m edges. The maximum possible degree is ten, so every realization has nonnegative total degree defect D=10n-3m. A necessary lower edge bound for n>=3 is 5n<=3m+12. The previously certified divisible-six spectrum, for n=6q and q>=2, is [10q-4,20q-9] union {20q-7,20q}; the cases q=0,1 have spectra {0},{20}. Thus at divisible-six orders >=23 the defect condition, in addition to the lower edge bound, is D=0, D=21, or D>=27 (with D+3m=10n).

For each nonzero residue r modulo six define U(r) by the following explicit table:

| r | U(r) |
|---|---|
| 1 | 1,4,7,13,16 |
| 2 | 2,5,8,11,14,17,23 |
| 3 | 0,3,6,9,12,15,18,21,24,30 |
| 4 | 1,4,7,10,13,16,19,22,25 |
| 5 | 2,5,8,11,14,17,23 |

These sets are **uncovered by the positive table**, not lists of realizable defects and not lists of excluded defects. They include some cases already excluded by previous results. Let P(n,m,D) mean n>=23, 5n<=3m+12, and either n is divisible by six with D=0,21 or >=27, or n is not divisible by six and D is not in U(n mod 6).

**Theorem.** For all natural numbers n,m,D with D+3m=10n,

R(n,m) iff P(n,m,D) or there exist n0,m0,c>=0 such that R(n0,m0), n0<=22, n=n0+6c, m=m0+20c, and D+3m0=10n0.

This is an exact equivalence to a finite family of residual existence questions, not a completed list of every saturation size.

## Proof

1. The minimum full-rank saturated pads of orders 7,8,9,10,11 have sizes 12,14,15,17,19 and defects 34,38,45,49,53, respectively. Their literal triple lists and complete witness checks occur in `BergeResidueMinimalPads.lean`. Adding such a full-rank pad to an existing divisible-six realization preserves saturation. The divisible-six exact spectrum then gives all lower-band sizes for n>=23 and D>77. Indeed the residual order is at least 12 and the pad defect is at most 53; subtracting its edge count preserves the lower endpoint and subtracting its defect leaves a divisible-six defect at least 27 (for D>77 this follows also from the residue congruence). The detailed arithmetic is in `BergeArbitraryOrderBulk.lean`.

2. For 0<=D<=77, use the positive-only composition inventory `experimentos/corte10/berge-composed-positive-inventory.json`. It records 89 actual seed realizations with nonzero order residue, obtained by repeated unions of checked literal seeds. The input certificate theorem of each seed establishes saturation, edge count and a certified upper bound on the number of deficient vertices. The composition rule permits adding two components only when one is full-rank or the sum of their deficiency bounds is <=2. In every recipe the order and defect are additive and the order is <=23. The proofs of all 89 seed rows and five residue-transfer theorems are in `BergeComposedResidue1.lean` through `BergeComposedResidue5.lean`. They do not trust the Python search: each recipe uses the literal composition theorem and each numeric condition is proved in Lean. Padding by complete isolated six-blocks extends the seed to any larger n in its residue, preserving D. Three further rows come from the certified seeds (16,39), (17,45), (17,44), with defects 43,35,38 respectively; their padding transfers are certified separately. The two additional targeted seeds (10,22) and (11,22), of defects 34 and 44, are already used by the composed inventory.

   For each r and each admissible D in [0,77] (D mod 3 = r mod 3), either D is covered by the 89 rows and three extra rows or D lies in U(r). This assertion concerns only small integers, not hypergraph realizability. The five finite arithmetic lemmas in `BergeComposedGlobal22.lean` establish it using bounded interval cases and `norm_num`. In particular D=0 at r=3 belongs to U(3); omitting it would make the arithmetic statement false. The correspondence proves sufficiency of P for every n>=23.

3. Necessity: if R(n,m) holds and n<=22, use n0=n,m0=m,c=0. If n>=23 and n is divisible by six, the previous spectrum proves P. Otherwise the lower edge bound holds. If D is outside U(n mod 6), P holds. If D is inside, its largest possible value is 30. The sharp residual theorem proves R(n0,m0) with 7n0<=5D<=150, hence n0<=21 (in particular <=22), the same defect, and the required six-block padding identity.

4. Conversely, P implies realization by steps 1–2 (or the divisible-six theorem). A realization of a residual in the second disjunct implies realization of the specified larger order by complete-six padding. This proves the equivalence.

## Verification and research boundary

`CampaignII.Berge.arbitrary_order_global_reduction22` is the literal Lean theorem. The final module check `formalizacion/verificacion/corte10/berge-composed-global22-06.log` exited 0 and printed only propext, Classical.choice, Quot.sound for all five audited declarations. Earlier failed arithmetic-elaboration attempts are preserved as failed logs and are not accepted certificates. No native evaluation, sorry or added axiom is used. `BergeComposedGlobal22.lean` contains the exact table U. The Python inventory is a reproducible positive-only search record; its absence of a row is never a negative proof.

The conventional proof `berge-defect-thirty-structural-worker6.md` and independent review establish the low defect band through 20, and exclude D21 at r3, D22 at r4 and D23 at r5, on the conventional proof level. Separate local block enumeration and its independent algorithmic cross-check target D23 at r2 and D24 at r3. They are not assumed in the reduction theorem. Further kernel certification of those negative reductions and the remaining finite orders is required. A small-order bound or exhaustive search does not by itself classify the spectrum.
