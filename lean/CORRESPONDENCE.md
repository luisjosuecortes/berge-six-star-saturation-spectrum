# Paper-to-Lean correspondence

In namespace `CampaignII.Berge`, the unconditional statement on all natural n,m is `arbitrary_realized_iff_exact_spectrum_analytic`, with the identical alternative declaration `arbitrary_realized_iff_exact_spectrum`. The guard `3*m≤10*n` prevents spurious truncated defects. `ArbitraryRealized n m` quantifies over actual finite simple saturated three-uniform hypergraphs, not a numerical surrogate.

| Mathematical assertion | Verified declaration or module |
|---|---|
| All-order constructive sufficiency | `arbitrary_spectrum_formula_positive` |
| Exact residual reduction | `arbitrary_order_global_reduction22` |
| Divisible-six spectrum | `Positive.exact_spectrum_all_orders` |
| Four exceptional low pairs | `spectrum_low_exception_impossible` |
| Earlier high-end residual pairs | `spectrum_open_high_reduction`, `spectrum_small_next_impossible` |
| (15,40) descent | `spectrum_fifteen_forty_descent` |
| (10,25) non-realizability | `spectrum_ten_twentyfive_impossible` |
| (9,22) non-realizability | `spectrum_nine_twentytwo_impossible` |
| (9,20) non-realizability | `spectrum_nine_twenty_impossible` (high and cap-eight, cap-seven obstructions) |
| (8,19) analytic non-realizability | `spectrum_eight_nineteen_impossible_analytic` (degree-nine and cap-eight obstructions) |
| (8,19) alternate literal refutation | `spectrum_eight_nineteen_impossible`, `RUP.n8t0_literal_impossible`, `LocalObstruction.cliqueRoot1_excluded`, `LocalObstruction.cliqueRoot2_excluded` |
| All-order equivalence with explicit defect | `arbitrary_order_exact_spectrum_analytic`, `arbitrary_order_exact_spectrum` |
| All-order equivalence without defect hypothesis | `arbitrary_realized_iff_exact_spectrum_analytic`, `arbitrary_realized_iff_exact_spectrum` |

Both unconditional equivalences are included in the standalone project.
The preferred analytic closure consists of 190 local modules; the
alternate closure consists of 305 (312 distinct local modules in total).
The positive witnesses are literal constructions. The 285 small
positive pairs were independently verified from 66 input edge sets.
The 21 reports of the original integrated audit use only the standard
foundational axioms. See [the archived records](../verification/lean-2026-11-30/)
and [the proof index](../paper/supplement/PROOF-INDEX.md).
A clean standalone rebuild was not executed on the storage-constrained host.
