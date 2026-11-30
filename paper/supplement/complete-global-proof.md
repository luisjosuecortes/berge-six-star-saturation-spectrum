# Complete arbitrary-order Berge six-star saturation spectrum

Corte 11, 30 November 2026. The unconditional classification is now kernel-certified by two proofs. This note gives the complete proof map, with analytic nonexistence arguments and the literal positive witness data supplied in the accompanying files.

## Statement and conventions

Let H be a simple 3-uniform hypergraph on n vertices and m edges, Berge-K_{1,6}-saturated: no Berge star with six distinct leaves and six distinct hyperedges occurs, and inserting any absent triple creates such a star. Write D=10n-3m, which is nonnegative by the degree-ten bound. For n<=6, the spectrum consists of choose(n,3). For n>=7, the exact spectrum is specified by these conditions:

* 5n <= 3m+12;
* (n,m) is none of (7,8),(7,9),(8,10),(9,11);
* D satisfies the following residue table, always with D+3m=10n.

| n mod 6 | Allowed D |
|---:|---|
| 0 | 0, 21, or D>=27 |
| 1 | 10, or D>=19 |
| 2 | 20, or D>=26 |
| 3 | 27, or D>=33 |
| 4 | D>=28 |
| 5 | 20, or D>=26 |

In particular the congruence D congruent to n mod 3 is already imposed by the degree identity. The formula is not a claim about other uniformities or larger stars.

## The constructive direction (unconditional, kernel checked)

For n<=6 the complete system is saturated vacuously. For n=6q, q>=2, use the established exact spectrum [10q-4,20q-9] together with 20q-7 and 20q (`Positive.exact_spectrum_from_two`). For n>=23 not divisible by six, the arithmetic upper condition avoids every remaining defect in `BergeComposedGlobal22`; the constructive theorem `composed_residue_positive` then applies, with the displayed lower bound. Its proof is in `berge-composed-global-reduction22.md` and `berge-sharp-residual-and-composition.md`.

For 7<=n<=22 and n not divisible by six, all 285 permitted pairs are supplied by the rank-compatible explicit constructions in `../../verification/berge-small-positive-recipes.json and small-positive-complete.json`. The 66 distinct inputs to the table are actual checked hypergraphs or previously certified rank-compatible constructions, not existence assumptions. Their new Lean adapters are in `BergeSmallPositiveInputs.lean`; the five residue modules `BergeSmallPositiveResidue1` through `BergeSmallPositiveResidue5` certify the whole table. The composition theorem allows disjoint unions when one component has no deficient vertex or when the two nonzero deficiency bounds sum to at most two (sufficient compatibility from bounds; the exact criterion uses actual deficiency counts). It preserves the actual saturation and edge count. `BergeSpectrumFormulaPositive` proves by finite decidable arithmetic that each row required by the formula occurs in its corresponding positive table. No negative conclusion is drawn from the table.

Thus `arbitrary_spectrum_formula_positive n m D hD hf` proves actual saturated realizability for every pair satisfying the formula. It contains no hypothesis of realization and no computational exclusion premise.

## Necessity: reduction with no unproved structural premises

The general degree bound gives D>=0. The small complete-system lemma gives the n<=6 answer. For n>=7, the lower counting bound gives 5n<=3m+12. `BergeSmallLowerObstructions` excludes all four small exceptions by direct low/active incidence arguments. `BergeLowDefectBand` gives the exact first twenty defect units. The known exact spectrum deals with residue zero.

Consequently, if a realization violates the formula it must be in one of the following seven residue/defect classes:

* residue 2: D=23;
* residue 3: D=21,24,30;
* residue 4: D=22,25;
* residue 5: D=23.

There are seven pairs (residue,defect) in this list. Deleting every isolated complete six-block gives a smaller saturated hypergraph with the same D and residue, with 7*n0<=5*D. Orders at most six cannot realize these seven classes because they are complete. Direct integer arithmetic gives exactly these candidate residual pairs:

| Residue | D | Candidate (n0,m0) |
|---:|---:|---|
| 2 | 23 | (8,19), (14,39) |
| 3 | 21 | (9,23), (15,43) |
| 3 | 24 | (9,22), (15,42) |
| 3 | 30 | (9,20), (15,40), (21,60) |
| 4 | 22 | (10,26) |
| 4 | 25 | (10,25), (16,45) |
| 5 | 23 | (11,29) |

This is `spectrum_open_high_reduction`. The three pairs (9,23), (10,26), (11,29) are impossible by the small maximum-nine defect bounds of `BergeNextDefectExclusions`, together with the previously established complete-six isolation and crossing-ten estimates. The literal statement is `spectrum_small_next_impossible`.

For each of (14,39), (15,42), (15,43), (16,45), (21,60), the inequality 5D < 7n+43 holds. If any isolated complete six-block exists, deleting all such blocks strictly reduces n and preserves D. If none exists, the sharp crossing bound forces no degree-ten vertices at all, so the maximum degree is at most nine. This dichotomy is `spectrum_descent_or_maxnine`.

At orders 14 and 15 with D<=n+9, the verified max-nine gap excludes the second branch. The first branch reduces (14,39) to (8,19), (15,42) to (9,22), and (15,43) to (9,23), already impossible; a further reduction to order 2 or 3 is impossible by the tiny complete-system edge counts. This is `spectrum_fourteen_fifteen_descent`.

At orders 16 and 21 with D<=n+9 and cap nine, let y count degree-nine vertices, w count degree<=8, l count degree<=7. The threshold budget and weighted wide-neighbor cover imply y+w=n, w+l<=9, y<=4l and l<=w, hence y>8 at both orders. The near-dense lemma makes every wide neighbor strong. Each degree-nine vertex belongs to a regular six-block with four core degree-nine vertices and two low ports. Choose a nine-vertex, a second outside its core, then a third outside the first two cores. A nine-vertex cannot be a port, and intersecting regular blocks are equal. These three blocks are therefore pairwise disjoint. They force at least 18 vertices and at least six low vertices. This contradicts n=16 immediately; at n=21 the threshold bound and y+w=n, y<=4l, l<=w imply l<=4. This proves `three_regular_blocks_of_many_nines` and `sixteen_twentyone_near_dense_impossible`. If isolated blocks had existed instead, (16,45) reduces to (10,25), and (21,60) to (9,20) or (15,40). This is `spectrum_sixteen_twentyone_descent`.

It follows that only the five literal finite statements listed below are needed. The Lean theorem `arbitrary_spectrum_from_five_obstructions` establishes this exact conditional equivalence with the constructive formula. It has the five exclusions as one explicit propositional hypothesis, not axioms.

## Discharge of the five remaining pairs

The conditional theorem is now unconditional. Here are the complete local arguments and their checked declarations. The analytic proof uses only actual saturation, link rank, structural counting and finite arithmetic; no exhaustive enumeration of hypergraphs is used to exclude a pair.

| Pair | Analytic argument | Checked declaration |
|---|---|---|
| (8,19) | Degree ten: isolated neighborhood gives 20 edges, crossing gives at most 15. Degree nine: the six-set charging argument has zero wholly exterior triples, so total degree <=54<57. Cap eight: weak/no-wide cut or strong-wide four-core incidence budget. | spectrum_eight_nineteen_impossible_analytic |
| (9,22) | Degree ten gives 21 or at most 16; degree nine gives total degree <=57; under cap eight, D<=24, weighted shadow cut and the wide-vertex budget contradict shadow size five. | spectrum_nine_twentytwo_impossible |
| (9,20) | Degree ten gives 21 or at most 16; degrees nine and eight each force total degree <=57<60. With cap seven the total deficit from seven is three: exclude wide seven-centers, then use tight cuts on the three possible degree profiles. | spectrum_nine_twenty_impossible |
| (10,25) | Degree-ten descent, cap-nine weighted budget and cap-eight weighted shadow cut. | spectrum_ten_twentyfive_impossible |
| (15,40) | Delete isolated complete six-blocks if present, leaving (9,20); if none, the crossing-ten case is impossible and cap nine gives a contradiction by regular blocks (including irregular nine vertices) or the all-eight endpoint. | spectrum_fifteen_forty_descent |

For (15,40) the degree-ten crossing bound uses the sharp residual estimate: with residual order 15 and D=30, there is at most one crossing degree-ten vertex; its six-neighborhood costs at least 17 defect units. The nine exterior vertices have defect at most 13, all have cap nine, and degree-nine vertices must have wide low neighbors within that exterior. The threshold budget forces exactly seven degree-nine vertices and two degree-seven vertices. Their regular blocks share the same two ports, which forces identical four-cores, contradicting seven degree-nine vertices. If no crossing ten occurs, use the order-fifteen regular block proof: the global weak-wide cover forces some regular block whenever there is a nine-vertex; the exterior budget forces a second regular block if any exterior nine exists. Both one- and two-block alternatives have already been excluded by the literal exterior incidence arguments. Without a nine all degrees are eight at defect 30, contradicted by the all-eight lemma. The isolated-block branch reduces to (9,20) because the only smaller possible order is 3 or 9 and the complete order-three system has defect 27.

The detailed self-contained conventional proof chain is organized by the accompanying supplementary notes: the first-twenty and next-defect proofs, small lower exceptions, order-15 irregular and crossing lemmas, order-10 analytic proof, order-9 high and cap-seven proofs, the two new order-9 cap-eight notes, and the order-8 analytic proof. Earlier notes describe interim reductions; any statement there that a final finite obligation was open is historical and superseded by the present proof. The complete six-divisible proof, residual estimates, and large-order positive coverage remain those of the previous article. The finite small-order positive table is now supplied as 66 literal inputs, 285 rank-compatible recipes, and an independent exact verifier.

## Formal conclusion

The five-obligation reduction, the four/three/two-obligation reductions, and both final exclusion wrappers are checked on literal hypergraphs. In particular, for every n,m in the natural numbers, without an auxiliary hypothesis,
```lean
CampaignII.Berge.arbitrary_realized_iff_exact_spectrum_analytic (n m : ℕ) :
  CampaignII.Berge.ArbitraryRealized n m ↔
    3 * m ≤ 10 * n ∧ CampaignII.Berge.SpectrumFormula n m (10 * n - 3 * m)
```
The explicit guard is necessary because subtraction in Lean's natural numbers truncates at zero. The equivalent defect-parametrized theorem assumes the exact balance D+3m=10n. The analytic proof does not import the SAT/RUP or clique-root proof modules. The separately checked theorem `arbitrary_realized_iff_exact_spectrum` instead uses the three certified canonical roots for (8,19), and has the identical literal conclusion. Both have axiom list [propext, Classical.choice, Quot.sound]. The integrated project root and final theorem audit exited zero. These are kernel checks using the pinned cached dependencies; they are not a claim that a clean, from-scratch Mathlib or Lake rebuild has been performed.
