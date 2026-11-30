# Bounded SAT/LRAT and kernel RUP feasibility experiment

Worker 21; CPU 4. This experiment uses the existing forbidden masks from the
first order-eight local case. It does not repeat completed tree chunks,
rebuild Mathlib, or establish a new complete local impossibility theorem.

## Exact input and encoding

The fixed case is (n,m,cap)=(8,19,9), missing link pair {1,2} at center 0.
The fixed and optional masks are I=39374 and A=72057594035830784, with
nine fixed edges and 35 optional edges in the lexicographic universe of
56 sorted triples. The model must select ten optional edges.

DIMACS variables 1 through 35 correspond to the ascending set-bit indices
of A, recorded exactly in berge-lrat-n8t0-worker21.json. In Lean every
DIMACS literal x maps to (|x|-1, x>0). A forbidden rule mask R is discarded
if it contains an edge outside I OR A. Otherwise the fixed edges in I
are removed and the rule gives a clause of negated optional variables.
There are 622 distinct projected clauses. Subsumption retains 576: each
retained clause comes from an original rule, and a removed clause
contains a retained smaller clause. No new hypergraphs were searched.

For 1<=i<=35 and 1<=j<=min(i,10), introduce s(i,j), meaning that at least
j of the first i optional variables are true. Allocate the 305 auxiliary
DIMACS variables in increasing (i,j), beginning at 36. Treat s(i,0) as
true and s(i,j) for j>i as false. For each state emit
  (not s(i,j) OR s(i-1,j) OR x_i)
and, if j>1,
  (not s(i,j) OR s(i-1,j) OR s(i-1,j-1)),
omitting nonexistent s(i-1,j) literals. Require s(35,10) by a unit clause.
These are exactly the two conjuncts of the backward implication
s(i,j) -> [s(i-1,j) OR (x_i AND s(i-1,j-1))].
Every assignment selecting ten optional edges satisfies all counter
clauses by interpreting the states as the corresponding prefix counts.
Conversely a true threshold state entails the stated prefix lower bound
by induction on i. Thus this is an exact existential encoding of at
least ten selected optional edges, which is sufficient for excluding
the required exactly-ten-edge model.

The generated CNF contains 340 variables, 1152 clauses and 14399 bytes.
CaDiCaL, installed alongside Lean 4.19.0, was invoked with --lrat
--binary=false --quiet --unsat --shrink=0. It returned UNSAT (solver
exit 20) in 0.018 seconds, producing 42332 bytes of ASCII LRAT:
359 additions, 58 deletion actions, no RAT additions. All additions
are RUP. A backward dependency closure from the final empty clause
retains 632 original clauses and 308 additions, with 7102 hint
references. The trimmed manifest records the exact original clause IDs,
renumbered clauses and all renumbered hints. Removing deletions and
unreferenced clauses is legitimate for this all-RUP dependency DAG;
the eventual Lean proof must still verify every inference.

The external result is a computational refutation of the CNF, not yet a
kernel-certified CNF UNSAT statement or a literal hypergraph theorem.
The semantic clause bridge must prove that a literal candidate yields a
satisfying assignment, using the existing checked forbidden-rule
soundness theorem and the prefix-count interpretation. Each retained
forbidden clause's original rule must itself be checked or otherwise
proved sound. No reliance on the solver's exit status suffices.

## Stock Lean LRAT checker: diagnostic limitations

The installed source Std.Tactic.BVDecide.LRAT.Checker defines check
and check_sound, and its native implementation is a useful executable
checker. However the installed bv_decide and bv_check elaborators invoke
Lean.ofReduceBool. That is not allowed under the campaign's axiom
restriction; neither tactic was used to certify an answer.

A direct ordinary-kernel proof of the full trimmed root using
check_sound and by rfl was attempted once with a 75-second timeout.
Lean aborted with stack overflow, exit 134. The unverified file remains
under formalizacion/drafts/BergeLRATN8T0Worker21.lean. A tiny test with
CNF [(x),(not x)] and LRAT addEmpty 3 [1,2] evaluates to true via #eval,
but its ordinary by rfl and by decide checks both fail to reduce the
stock check expression definitionally. These tiny failures are retained
in drafts and logs; they are not certificates. The initial tiny test
also had a type-abbreviation field-notation error, corrected before
the subsequent diagnostic. No increased-stack root replay or prolonged
checker attempt was performed.

This establishes a practical blocker for the stock checker under the
specified restrictions, not an impossibility theorem about all
axiom-free implementations or every possible proof of its result.

## New kernel-certified RUP-only checker and actual samples

BergeRUPChecker.lean uses the actual Std.Sat.CNF.Clause Nat semantics.
A partial assignment is represented by positive and negative Nat
bitmasks. For a target clause C, assume the opposite of every literal
of C. Given the ordered LRAT hint clauses, filter out each known-false
literal. An empty remainder is a conflict; a singleton is forced true
and extends the known assignment; any other remainder rejects the
certificate. The proof of checked_rup shows, for every Boolean
assignment a, that check C hints = true and satisfaction of every hint
clause imply C.eval a = true. It proves preservation of the known-mask
truth invariant by Nat.testBit_or and Nat.testBit_two_pow, and then
uses induction on the explicit hint list. It does not rely on
native_decide, Lean.ofReduceBool, external solver correctness, or an
unchecked SAT oracle.

The new module individually compiled (exit 0). The checked_rup theorem
reports exactly [propext, Quot.sound]. A separate new module,
BergeRUPRootSamples.lean, contains three actual RUP additions from the
full root refutation, with their exact target and hint clauses:

| Original action ID | Target length | Ordered hints | Ordinary rfl check |
|---:|---:|---:|---|
| 1153 | 1 | 4 | passed |
| 1302 | 5 | 121 | passed |
| 1511 | 0 | 4 | passed |

Action 1302 has the largest retained hint count. Action 1511 is the
actual final empty clause. All three conditional soundness theorems
compiled in one bounded module (exit 0); all report [propext,
Quot.sound]. There was one harmless exponentiation threshold warning
for exponent 339. These checks do not assert that the intermediate
hint clauses of 1511 have already been proved from the original CNF.
The other 305 RUP additions and their dependency assembly remain
unverified by the kernel. An independent ordinary Python diagnostic
did verify the sequence of unit propagations for all 308 retained
actions, using only the stored hint clauses.

The alternative therefore appears viable for further bounded,
per-action or chunked verification: even the largest real retained
hint list passed ordinary kernel reduction. A full certification still
needs all action checks, proof that each hint is a previously derived
clause or an input clause, the dependency assembly proving the empty
clause from the input, and the graph-to-CNF semantic bridge described
above. The present bounded experiment stops before these steps.

## Files and validation

- experimentos/corte10/berge-lrat-n8t0-worker21.py
- experimentos/corte10/berge-lrat-n8t0-worker21.cnf
- experimentos/corte10/berge-lrat-n8t0-worker21.lrat
- experimentos/corte10/berge-lrat-n8t0-worker21.json
- experimentos/corte10/berge-lrat-n8t0-worker21-trimmed.json
- experimentos/corte10/berge-rup-trim-worker21.py
- formalizacion/CampaignII/BergeRUPChecker.lean
- formalizacion/CampaignII/BergeRUPRootSamples.lean
- formalizacion/drafts/BergeLRATN8T0Worker21.lean (unverified)
- formalizacion/drafts/BergeLRATN8TinyWorker21.lean (diagnostic failure)
- formalizacion/drafts/BergeLRATN8TinyDiagWorker21.lean (diagnostic failure)

Exact exit files and logs are in formalizacion/verificacion/corte10,
with prefixes berge-lrat-*worker21 and berge-rup-*worker21. The final
RUP modules were checked with the installed Lean 4.19.0, taskset -c 4,
one Lean thread, timeouts 75 seconds (generic) and 45 seconds
(samples). Only their new .oleans were generated. No running check
remains. No root imports or prior certificates were modified.

SHA-256 of the frozen data and verified Lean source:
- CNF: 9b51bdeeabba43880cb922032682973bf38ecaafe81463d4ef52e72e5926e8e6
- LRAT: d420a0f689d65d7b9f31c64ef109e1d9f793ba004db9e99ed3b8510c356f2435
- encoding manifest: 0074e451edfb507a0ebd1b827170725027882f383d3d1bdec76fb3c00d252d05
- trimmed manifest: f92caa50c337b61608042871096ee707e3ceb159ab8fcf14d2aa1ecc36dedb67
- generic RUP module: af96dc30c9154a8f1616222cb117aac459d82efe762dc7f5249a2f107aa58f59
- RUP samples module: d1ec61949d354ec8bf66917feda518235f0b6a33429312f7876f22fab026dea4
