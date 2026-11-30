# Complete kernel RUP refutation of the order-eight maximum-nine CNF

Worker 21; Corte 10. The retained 308 RUP additions have now all been
assembled into an unconditional Lean proof of CNF unsatisfiability.

## Statements and exact input

Import CampaignII.BergeRUPN8Root. In namespace CampaignII.Berge.RUP:

    n8t0_core_unsat : CNF.Unsat n8t0CoreCNF
    n8t0_full_unsat : CNF.Unsat n8t0FullCNF

The formula definitions are in BergeRUPN8CoreInput.lean. The full input
consists of the exact 1152 clauses, in their original DIMACS order.
Each clause is represented by a list of pairs (abs(literal)-1, literal>0).
The 36 input blocks have 32 tagged clauses each. Their flattening,
with tags removed, is n8t0FullCNF. Filtering for the true tags and
removing the tags is n8t0CoreCNF, exactly the 632 original clauses
in the retained backward dependency closure. The certified theorem
n8t0_core_subset_full proves that every retained clause belongs to the
full formula.

The generator experimentos/corte10/berge-rup-n8-assembly-worker21.py
reads the frozen full CNF and retained certificate. It checks the
CNF and LRAT source hashes, the original clause index/content agreement,
the exact action count, and that every reference is strictly earlier
than the referring action. It emits the new Lean sources and their
SHA-256 manifest. It does not call a solver or repeat an old build.

## Kernel assembly

The theorem n8t0_input_sat proves satisfaction of each selected
original clause from satisfaction of n8t0CoreCNF. Four modules
BergeRUPN8InputProofs00 through 03 instantiate it for 158 clauses each.
Each membership proof is a small getElem? definitional equality
inside the corresponding 32-clause tagged block.

For every learned clause C, the generator emits its precise literal
list and its ordered hint clause list. For each of the 305 not
previously checked additions, the equality check C hints = true is
proved by rfl, using the already certified BergeRUPChecker.checked_rup.
The three previously certified sample soundness theorems for original
actions 1153, 1302 and 1511 are reused rather than re-evaluating their
checks. All 308 implication proofs apply the earlier clause satisfaction
theorems to an arbitrary assignment satisfying the core. The small
n8t0_hint_cons and n8t0_hint_all lemmas assemble these implications
without a large simplifier search. No hint satisfaction is assumed
without proof from the input and earlier additions.

The 19 ordered derivation modules BergeRUPN8Derive00 through 18
cover all 308 retained actions and all 7102 ordered hint references.
The final action 1511 derives the empty clause. In the root module,
suppose a Boolean assignment satisfied the core. The assembled
n8t0S1511 says that this assignment satisfies the empty clause, which
is definitionally false; contradiction. Thus the core is unsatisfiable.
Since its clauses are a subset of the original formula, satisfaction
of the full formula would imply satisfaction of the core, another
contradiction. This proves both unconditional CNF.Unsat statements.

The proof does not use native_decide, Lean.ofReduceBool, the stock
LRAT checker, a solver correctness axiom, or an external certificate
validity assumption.

## Verification and resources

All 25 new modules individually compiled exit 0, using the installed
Lean 4.19.0, CPU4, one Lean thread and 75-second timeout per module.
The successful core input run is recorded as
berge-rup-n8-core-input-worker21-03.log/.exit. Its first two attempts
failed before successful checking because the -M option was interpreted
as an unknown max_memory option and an address-space ulimit prevented
thread creation. The successful batch used ordinary per-module timeout,
one CPU, measured process RSS, and a free-disk guard; no old module
was rebuilt. The measured largest resident set size was 1523484 KiB.
The 25 new .olean files occupy 15910560 bytes. No disk guard triggered,
and the batch and root both exited normally. No checker remains running.

The final root log BergeRUPN8Root-worker21-01.log reports exactly:

    'CampaignII.Berge.RUP.n8t0_core_unsat' depends on axioms: [propext, Quot.sound]
    'CampaignII.Berge.RUP.n8t0_full_unsat' depends on axioms: [propext, Quot.sound]

A post-build audit verified all 25 source hashes against the manifest,
each successful exit file, each .olean, all 28 printed axiom reports,
and absence of sorry/admit/native_decide/ofReduceBool in the new Lean
sources. All reports contain only propext and/or Quot.sound. The
successful modules account for all 632 input proofs and 308 derived
clause implications.

Source hashes:
- BergeRUPN8CoreInput.lean: 76790c53ed5bf95db4ebc7b6916cdfbbdc46fe8c975ff2451bbe3f2a19e2acec
- BergeRUPN8Root.lean: c0a2c7c721c7d20003adf55fcac85d3f573c79035b4647e70b0a7badd41f4364
- generator: ae3eebe06dfdd38cac113dba059f954b011ac228c2b7df8bfc2069fd5e8be47e
- manifest: e39c9f3d1793a46836c04a4fab522183d6e94571c1cf920c58cc3bba3ec248d2
- frozen CNF: 9b51bdeeabba43880cb922032682973bf38ecaafe81463d4ef52e72e5926e8e6
- frozen LRAT: d420a0f689d65d7b9f31c64ef109e1d9f793ba004db9e99ed3b8510c356f2435

## Scope

This completes the assigned exact CNF refutation, not by itself the
literal Berge hypergraph exclusion. The remaining separate task is
to prove that a literal candidate for this normalized high-centered
block yields an assignment satisfying the exact full or core CNF:
forbidden-rule correspondence and threshold counter semantics.
Prime and the other assigned workers own that bridge. No other root,
old chunk or historical certificate was rebuilt. No root import was
edited.
