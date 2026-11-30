# Arbitrary-order Berge six-star spectrum: exact constructive direction and five finite obstructions

Corte 10, 30 November 2026. This is a proof-integration note, not an assertion that every required kernel proof has been completed. The finite obstructions below have conventional symbolic or exact computational arguments; the final unconditional Lean equivalence is still open.

## Statement and conventions

Let H be a simple 3-uniform hypergraph on n vertices and m edges, Berge-K_{1,6}-saturated: no Berge star with six distinct leaves and six distinct hyperedges occurs, and inserting any absent triple creates such a star. Write D=10n-3m, which is nonnegative by the degree-ten bound. For n<=6, the spectrum consists of choose(n,3). For n>=7, the proposed complete spectrum is specified by these conditions:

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

For 7<=n<=22 and n not divisible by six, all 285 permitted pairs are supplied by the rank-compatible explicit constructions in `experimentos/corte10/berge-small-positive-recipes.json`. The 66 distinct inputs to the table are actual checked hypergraphs or previously certified rank-compatible constructions, not existence assumptions. Their new Lean adapters are in `BergeSmallPositiveInputs.lean`; the five residue modules `BergeSmallPositiveResidue1` through `BergeSmallPositiveResidue5` certify the whole table. The composition theorem allows disjoint unions precisely when one component has no deficient vertex or when the two nonzero deficiency bounds sum to at most two. It preserves the actual saturation and edge count. `BergeSpectrumFormulaPositive` proves by finite decidable arithmetic that each row required by the formula occurs in its corresponding positive table. No negative conclusion is drawn from the table.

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

## Remaining literal formal obligations and the conventional arguments

| Pair | Conventional argument | Kernel status |
|---|---|---|
| (8,19), (9,22) | `berge-defect23-r2-defect24-r3-obstructions-worker27.md`, fixed maximum-link cases, exhaustive integer enumeration and independent exact augmenting-matching enumerator | Degree-ten exclusion, maximum-link types, actual fixed spokes, literal optional edge universe and generic certificate soundness checked; only some actual subtrees checked; root not checked. |
| (9,20), (10,25) | `berge-defect-25-30-residue-exclusions-worker6.md`, exact link-domain enumeration; (10,25) cap-eight reduction | Conventional exhaustive computation only, with the generic finite-proof infrastructure available. |
| (15,40) | Same worker6 proof, sections 1-2; refined irregular-nine budget and regular blocks, shadow-complement contradiction | Symbolic conventional proof, not yet checked as a full literal Lean theorem. |

The exact computations are not random failed searches. The former checks six canonical maximum-link cases; the latter checks ten canonical cases with 14,967 visited states and no complete witness. Their completeness follows from the rank classification of local links, fixed canonical root, all compatible branches being visited, and only necessary pruning. Existing results and author-distinct reviews of the former are retained. The second argument requires a completed independent adversarial review before external dissemination; an earlier author-distinct short proof of the stripped order-21 case is in `berge-defect30-order21-worker24.md`.

The positive direction and all reductions in this note are kernel-certified. A complete conventional computer-assisted classification is the intended synthesis of the supplied arguments, subject to independent review of the remaining pieces. Do not state that the five-obligation hypothesis has been discharged in Lean; do not replace it with an axiom or `native_decide`. The finite root certificates, literal relabeling/translation, and full symbolic order-15 exclusion remain the exact next proof targets.
