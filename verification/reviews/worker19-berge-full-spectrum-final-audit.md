# Independent final review of the arbitrary-order Berge-six-star spectrum

Reviewer: worker19. This is an author-distinct, read-only review of the final
classification, its obligation-discharge chain, and the literal interfaces to
its local exclusions. I did not edit or compile any Lean source, replay any
certificate, or independently re-audit my own forbidden-clause or root-2
proof work. The earlier components are used at their checked interfaces.

**Verdict: PASS.** No gap was found in the final scope, the arithmetic spectrum
formula, or the discharge of the remaining finite obligations. The observed
final successful theorem reports contain only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. There is also a newly compiled
alternative final theorem whose negative direction is structural/analytic
rather than SAT/tree-based; its top-level interface and dependency scope are
reviewed separately below.

## 1. Literal meaning and unconditional final statement

`BergeCertificate.lean` defines a hypergraph as a finite set of finite vertex
sets. The three-uniformity predicate requires every edge to have cardinality
three. A six-star witness consists of one center, six distinct other leaves
and six distinct hyperedges, each containing the center and its assigned
leaf. Thus the forbidden object is a Berge copy of K_{1,6}, not an induced
star, a loose star, or a restriction on the ordinary shadow degree alone.
`BergeSixStarSaturated` is exactly three-uniformity, absence of such a star,
and creation of one by the insertion of every missing three-element edge.
Duplicate edges are excluded by the finite-set representation.

`ArbitraryRealized n m` means the existence of a literal saturated
hypergraph on Fin n with exactly m edges. This is the appropriate
realizability predicate for every finite order, up to bijective relabeling.
No divisibility, nonempty-order, rank, degree-profile, root-pattern,
residual-order, or solver premise remains in the final theorem.

The final statement in `BergeFullSpectrum.lean` is

    arbitrary_realized_iff_exact_spectrum (n m : Nat) :
      ArbitraryRealized n m ↔
        3*m ≤ 10*n ∧ SpectrumFormula n m (10*n-3*m).

The degree cap ten and the actual degree sum give
totalDefect(E)+3m=10n, so the guard 3m<=10n is essential and is derived,
not assumed, in the forward direction. In the reverse direction the guard
ensures that the natural-number subtraction D=10n-3m satisfies
D+3m=10n. Consequently no invalid excessive edge count can enter the
formula through truncated subtraction. The auxiliary parametrized theorem
`arbitrary_order_exact_spectrum` has the stated arithmetic hypothesis only;
the displayed final theorem removes even that auxiliary hypothesis.

## 2. Exact formula and arithmetic

The audited `SpectrumFormula` requires, for n<=6, exactly m=choose(n,3).
This is correct including n=0,1,2: no six-star is possible and every missing
triple would violate saturation. It is separately realized by the complete
small system. For n>=7 the formula requires 5n<=3m+12, the following defect
conditions, and absence of the four low-end exceptions (7,8), (7,9),
(8,10), (9,11):

| n mod 6 | Allowed total degree defect D=10n-3m |
|---:|---|
| 0 | 0, 21, or D>=27 |
| 1 | 10 or D>=19 |
| 2 | 20 or D>=26 |
| 3 | 27 or D>=33 |
| 4 | D>=28 |
| 5 | 20 or D>=26 |

The congruence D congruent to n modulo 3 is automatic from the defining
arithmetic identity; this table is not a claim that integers of a
wrong congruence are realizable. All inequalities are on edge numbers and
total degree defect, not the earlier divisible-six edge deficit d=D/3.
The lower condition is equivalent to m>=ceil((5n-12)/3) in the n>=7 range.
For n=6q>=12 the prior exact theorem has

    10q-4 <= m <= 20q-9, or m=20q-7, or m=20q.

Multiplication by three and subtraction from 60q gives exactly the
residue-zero line together with the lower endpoint. The hypothesis q>=2
is supplied by n>=7 and n mod 6=0, so the exceptional tiny order six is
not accidentally passed to that theorem.

The positive direction in `BergeSpectrumFormulaPositive.lean` is
unconditional apart from D+3m=10n and the arithmetic formula. For n<=6
it uses the literal complete system; for divisible-six n>=12 it uses
the theorem just discussed. For nonzero residue and n>=23 it invokes
`composed_residue_positive` only after proving that every permitted
SpectrumUpper value is outside RemainingDefect. I compared all six
lines with `RemainingDefect` in `BergeComposedGlobal22.lean`; no
intersection survives. The composed theorem uses the kernel-checked
residue tables up to D=77, and the established bulk padding theorem for
D>77. It does not infer nonexistence from an absent seed.

The remaining fourteen orders 7,8,9,10,11,13,14,15,16,17,19,20,21,22
are exactly the nonzero residues below 23 with n>=7. Each bounded Fin
range in formula_check_n has size floor(10n/3)+1, so it includes every
m satisfying D+3m=10n. The implications to smallKnown_n are checked
by ordinary kernel decision, followed by the already compiled literal
positive realizability theorem. This also accounts for the disputed
positive rows resolved in corte10. No unchecked arithmetic candidate
is treated as a construction.

## 3. Negative reduction and exhaustive obligation chain

`BergeGlobalSpectrumReduction.lean` proves that a realized pair is either
in the formula or yields a literal smaller realization in the listed
obligations. It handles tiny orders, the exact lower edge bound, the four
low exceptions and the already settled divisible-six spectrum before
the residual analysis. For D<=20 the imported first-twenty theorem
provides the five exact possibilities: D=0 in residue zero, D=10 or
19 in residue one (the latter with n>=7), and D=20 in residues two and
five. Thus every realized pair outside the formula and with D>20 has
one of the seven remaining congruent high-defect classes.

The sharp reduction is an actual equivalence with a saturated residual
on n0 vertices having m0 edges and 7n0<=5D. It removes complete isolated
six-blocks; defect and residue are preserved by n=n0+6c and
m=m0+20c. The use of the first-twenty theorem and the sharp residual
theorem is legitimate at their explicit hypotheses.

Independently checking the residual arithmetic: the tiny residual
possibilities n0<=6 have m0=choose(n0,3), giving no open class.
For n0>=7, D+3m0=10n0, the residue condition and 7n0<=5D give exactly
the following list:

| Residue, D | Residual (n0,m0) |
|---|---|
| 2, 23 | (8,19), (14,39) |
| 3, 21 | (9,23), (15,43) |
| 3, 24 | (9,22), (15,42) |
| 3, 30 | (9,20), (15,40), (21,60) |
| 4, 22 | (10,26) |
| 4, 25 | (10,25), (16,45) |
| 5, 23 | (11,29) |

These thirteen pairs are exactly SpectrumHighObligation, not a guessed
search range. The four low exceptions are proved literally impossible by
`spectrum_low_exception_impossible`. The three further small pairs
(9,23),(10,26),(11,29) are discharged by `spectrum_small_next_impossible`;
its cases cover both isolated/crossing degree-ten vertices and the
remaining cap-nine case.

The fourteen/fifteen descent with (14,39),(15,42),(15,43) uses the
crossing-cost inequality 5D<7n+43, valid at each of these parameters.
If there is no isolated six-block, the sharp bound gives cap nine and
the near-dense gap rules out the stripped graph. Otherwise deleting
isolated six-blocks leaves a genuine saturated graph of the same
defect, with n0>=7 by the tiny-order theorem, and forces c=1. The
targets are respectively (8,19),(9,22),(9,23), with the last already
excluded. The sixteen/twenty-one descent uses the same exact split:
(16,45) descends to (10,25); (21,60) to (15,40) or (9,20). The
cap-nine alternative is excluded by the large-residual degree budget
and regular-block argument. No arithmetic residual is substituted
for the literal saturation predicate.

Accordingly FiveObligations is precisely the conjunction of
non-realizability of (8,19),(9,20),(9,22),(10,25),(15,40).
Its implication to the global iff checks all eight disjuncts of the
high-obligation definition. The inverse in BergeSpectrumExactReduction
specializes the proposed global theorem to the five actual pairs;
their respective defects are 23,30,24,25,30, and none satisfies the
formula. There is no unaccounted residual premise.

The subsequent discharges are as follows.

- FourObligations eliminates (15,40) by descent to (9,20).
  Its total defect is 30. If isolated complete six-blocks occur, the
  residual has order 9 or 3; the order-three complete system is
  incompatible with defect 30, so the literal residual is (9,20).
  If there are none, the crossing-degree-ten theorem removes that
  possibility, and the cap-nine/cap-eight analytic lemmas exclude the
  remainder at the same order and defect.
- ThreeObligations removes (10,25). Its defect is 25, and the
  imported TenAnalytic.impossible has exactly the hypotheses
  n=10, totalDefect<=25 and literal saturation. It discharges
  degree ten, then degree nine, then the cap-eight case.
- TwoObligations removes (9,22), whose defect is 24.
  small_target_degree_le_nine applies to this literal target,
  NineAnalytic.degree_nine_impossible applies with n=9 and m>=20,
  and NineTwentyTwo.maxeight_impossible applies with D<=24.
  All three premises are established in the source. Thus the two
  remaining exclusions really are (8,19) and (9,20).
- FullSpectrum supplies those two final literal exclusions directly.
  It does not carry SpectrumTwoObligations as an unproved assumption.

Each reverse global-iff-to-obligations theorem specializes to the
corresponding remaining pairs, with the exact defect arithmetic.
The implication chain uses earlier theorems only; no circular
dependency or positivity assumption appears.

## 4. Final local exclusions

### (8,19): checked canonical roots

The final proof first extracts an actual saturated graph from
ArbitraryRealized 8 19. The normalization does not assume an
arbitrary graph is already in canonical form. For this target,
the degree-ten alternatives are eliminated by the isolated-ten exact
edge count or the crossing-ten upper bound. If every degree were
at most seven, the sum of degrees would be at most 56, contradicting
3*19=57. A maximal degree-eight or degree-nine vertex therefore
exists. The high-degree shadow lemma gives exactly five neighbors.
Its link is a ten-pair complete link with one or two missing pairs.
Two different missing pairs either meet in one vertex or are
disjoint, giving precisely three canonical types.

`BergeRootTransport.lean` uses an ambient permutation, not a
restriction or a mere count of possible links. It maps the actual
center and its shadow to the chosen labels, preserves saturation,
degree cap and cardinality, and proves exact incident-spoke equality.
All other edges avoid label zero, so the fixed-spoke and optional
containments are both literal. The mask theorems identify the
canonical edge sets with their decoded mask graphs; the code universe
is injective. The index model is the filter of actual decoded edges
belonging to the relabeled graph, whose image is exactly the graph.
Consequently StarFreeModel has the exact count 19 and the correct
degree cap, and the mask inclusions are proved.

The case split in BergeSpectrumEightExclusion exhausts Fin 3:

| Type | Missing link pairs | Degree cap | Fixed mask | Optional mask |
|---:|---|---:|---:|---:|
| 0 | {1,2} | 9 | 39374 | 72057594035830784 |
| 1 | {1,2}, {1,3} | 8 | 39372 | 72057594035830784 |
| 2 | {1,2}, {3,4} | 8 | 37326 | 72057594035830784 |

These are the exact argument values of n8t0_excluded,
cliqueRoot1_excluded and cliqueRoot2_excluded. Each is an
Excluded proposition on the same literal subtree8Codes universe.
The final proof introduces no assumptions about a normalized
graph's omitted edges, no additional saturation of a partial graph,
and no appeal to an external solver's UNSAT assertion.

For type 0, the actual model induces the optional assignment.
The checked count theorem gives 19-9=10 true optional variables.
The counter assignment agrees on those variables and satisfies the
threshold encoding. The integration theorem supplies all 36 retained
blocks: the eighteen forbidden blocks and the eighteen counter blocks.
It then contradicts the kernel-proved CNF.Unsat theorem for precisely
the retained CNF. My earlier forbidden-block work and root-2
compilations are used as existing checked dependencies, not reviewed
as if I were an independent author of those proofs. I checked the
new literal integration and all three root signatures, not the
individual search-tree nodes or RUP steps.

### (9,20): analytic degree branches

The total degree sum is 60 and defect 30. The degree cap ten is
first sharpened to nine: an isolated degree-ten closed neighborhood
would force 20+choose(3,3)=21 edges, not 20; a crossing degree-ten
neighborhood permits at most 15+choose(3,3)=16 edges, also impossible.
These are all possibilities for such a neighborhood. The source
then invokes NineAnalytic.degree_nine_impossible (n=9, m>=20, cap
nine), obtaining cap eight, and NineEight.degree_eight_impossible
(on Fin 9, m>=20, cap eight), obtaining cap seven. The latter uses
the literal normalized degree-eight center and both possible missing
pair patterns. Finally NineSeven.maxseven_impossible takes n=9,
m=20 and cap seven exactly. Its final proof derives the incidence
cost bound, eliminates wide sevens, proves that all degree-seven
shadows have size five, and covers the complementary cases of a
vertex of degree<=5 or none. Thus no assumption of minimum degree,
regularity or full rank is left unproved in the final application.
The local analytic theorems are checked at their interfaces and
terminal branch structure; this is not a line-by-line rederivation
of every lower-level charge inequality.

## 5. Alternative analytic final theorem

During this review, `BergeFullSpectrumAnalytic.lean` and its successful
log became available. It has exactly the same unconditional final
formula, with theorem name arbitrary_realized_iff_exact_spectrum_analytic.
Its (8,19) argument proves cap nine by the same checked target
lemma, cap eight using NineAnalytic.eight_degree_nine_impossible at
n=8 and m>=19, and then obtains False via EightAnalytic.maxeight_impossible
under that cap. The latter's final split covers all wide vertices:
either they all have degree at most five or one has degree at least
six. The required order and size conditions are explicit and discharged.
It reuses the already analytic (9,20) and the same obligation chain.

The transitive local source import graph of this alternative contains
190 CampaignII modules and no RUP, CNF, literal SAT root, canonical
root-mask or clique-root module. This confirms the advertised
separation from the SAT/tree nonexistence route at the dependency
level. It still uses the explicit checked positive constructions
and finite arithmetic tables. Calling it an analytic exclusion
proof is appropriate; calling the entire classification a wholly
computation-free proof would not be. I reviewed this alternative
at its top-level and checked-dependency interfaces, not every
underlying analytic inequality.

## 6. Existing verification evidence (no builds)

The following final successful records were read. Each paired .exit
file contains 0; each listed axiom report uses only propext,
Classical.choice and Quot.sound. The final source/compiled objects
exist. In particular the final global log contains a #check of the
unconditional theorem with the literal ArbitraryRealized predicate.

| Module | Successful log path relative to formalizacion/verificacion | Axiom reports |
|---|---|---:|
| BergeFullSpectrum | corte11/bergefullspectrum-01.log | 3 |
| BergeSpectrumEightExclusion | corte11/bergespectrumeightexclusion-01.log | 1 |
| BergeSpectrumNineTwentyExclusion | corte11/berge-spectrum-nine-twenty-exclusion-01.log | 2 |
| BergeSpectrumTwoObligations | corte11/berge-spectrum-two-obligations-01.log | 3 |
| BergeSpectrumThreeObligations | corte11/berge-spectrum-three-obligations-01.log | 3 |
| BergeSpectrumFourObligations | corte11/berge-spectrum-four-obligations-01.log | 4 |
| BergeSpectrumFiveObligations | corte10/berge-spectrum-five-obligations-01.log | 2 |
| BergeSpectrumExactReduction | corte10/berge-spectrum-exact-reduction-01.log | 1 |
| BergeSpectrumFormulaPositive | corte10/bergespectrumformulapositive-04.log | 1 |
| BergeGlobalSpectrumReduction | corte10/bergeglobalspectrumreduction-05.log | 3 |
| BergeSpectrumResidualDescent | corte10/berge-spectrum-residual-descent-02.log | 3 |
| BergeSpectrumLocalExclusions | corte10/berge-spectrum-local-exclusions-02.log | 2 |
| BergeSpectrumLargeResiduals | corte10/berge-spectrum-large-residuals-01.log | 2 |
| BergeCanonicalRootMasks | corte10/berge-canonical-root-masks-worker23-02.log | 6 |
| BergeN8T0LiteralRoot | corte11/berge-n8t0-literal-root-01.log | 2 |
| BergeFullSpectrumAnalytic | corte11/berge-full-spectrum-analytic-01.log | 4 |

The older global-spectrum-reduction attempts ending in 02 and 04
had exit 124. They are not the successful evidence: the later 05
record is exit 0 with the three required theorem reports. This
distinction is important when inspecting historical log names.
The root-1 final existing log and root-2 final existing log both
contain their respective exclusion axiom reports and successful
exit records.

The original final theorem has 305 modules in its local source
import closure, and the analytic alternative has 190. A read-only
metadata walk found no missing compiled object, no source newer than
its compiled object, and no imported local compiled object newer than
the object importing it, for either closure at inspection. A source
scan for leading axiom/placeholder/native_decide commands found none.
These metadata checks are supplementary, not a replacement for the
successful final transitive axiom reports; the latter are the stronger
evidence of absence of sorryAx, Lean.ofReduceBool and other
nonstandard axioms in the actual final theorem dependencies.

Key reviewed source SHA-256 hashes:

| Source | SHA-256 |
|---|---|
| BergeFullSpectrum.lean | 356f06d350eb9fd03e89463aae35801cf86fff49abc92db9b7a152f2f6e2450f |
| BergeSpectrumEightExclusion.lean | b6a1443c699ca7b0dbf493e6152e19ff7bd14ff7747d21e5960d3e8d5672e266 |
| BergeSpectrumNineTwentyExclusion.lean | 0b38d3ca8eba33b7f6508f45c6e3b4fa634a7ea3ed661a4e9c99c3f2e3e45721 |
| BergeSpectrumTwoObligations.lean | 3a911da97c05fbc44ad6f221e2ad34abbc6820691d99172e85d93a8fdb920ed1 |
| BergeSpectrumThreeObligations.lean | f617e52662d6fa3d4eee14aaa34b36174bb42f41386a87bf09a58727afe853f4 |
| BergeSpectrumFourObligations.lean | ea17df435eaae0574cd90ad1e8379cae271dbe23e493dc849762726670cac837 |
| BergeSpectrumFiveObligations.lean | 5cce5310064d0c8767ae3a520c603fbf74634feaf1de784daa7b169a2946dd75 |
| BergeSpectrumExactReduction.lean | 936a42c33538cc0ce5d7936129c264217176bd2ed5a6cacb7496a27e41b4581a |
| BergeSpectrumFormula.lean | e6f3b41cfc347db5665cc4e33136b119d3de8aa8bbb7bf406dd8369ae0e5f5ed |
| BergeFullSpectrumAnalytic.lean | 8dabd959ebc6b529406bbe2f386bd6d5f228240a2dab90d3ac35d4400640713c |

Final original log SHA-256:
`d0483e01a9f3221f75e55786cdd820a82f696e47ccd46e142c08650c283c4d44`.
Final analytic log SHA-256:
`89b2a3f0097c25de3f94e88774ae981297515fc6804c79140ce707ea84502aa0`.

This audit supports the exact all-order size spectrum of finite
simple three-uniform Berge-K_{1,6}-saturated hypergraphs, not an
isomorphism classification of all such hypergraphs, saturation for
other uniformities or forbidden stars, or a literature-priority
claim. No independent compilation or replay is claimed.
