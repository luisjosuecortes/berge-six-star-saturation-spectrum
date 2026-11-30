# Literal forbidden-clause semantics for the retained n8t0 CNF blocks

The root in question has order 8, target size 19, maximum degree 9,
fixed included mask 39374, and optional mask 72057594035830784. Its
edge-code universe is the already compiled `subtree8Codes : Fin 56 →
Code 8`, whose decoded hyperedges are provably distinct. The optional
indices are precisely 21 through 55, corresponding to zero-based Lean
variables 0 through 34. DIMACS labels are one greater.

## Construction and correspondence

The original forbidden rule source is worker27's
`experimentos/corte10/berge-two-defect-tree-worker27.json`, first root
record. Worker21's input contains 576 projected forbidden clauses,
followed by threshold clauses. The first eighteen input blocks each
contain 32 rows. A row's Boolean tag records whether the clause is in
the retained LRAT core.

The new emitter `berge-rup-n8-forbidden-emit-worker19.py` identifies
an original rule for every retained forbidden clause. It checks the
source SHA-256 against the SAT metadata, the ordered code universe
against the compiled subtree's code-list source, the root masks and
optional range, and every retained/unretained tag and literal list
against the existing Lean input source. For a rule with mask R,
the projected DIMACS list is exactly the increasing list of i-20
for optional positions i in R. Rules with bits outside I union A
are not used. Source witness pairs are decoded into the six actual
leaf and edge codes, preserving their original assignment. When a
degree rule has no witness, its witness field is none.

There are 324 retained forbidden clauses. Their counts in blocks
B00 through B17 are respectively

    19, 32, 32, 32, 32, 32, 31, 24, 0,
     1,  6,  4,  9,  7, 12, 11, 13, 27.

The emitter writes a source-index correspondence manifest
`berge-rup-n8-forbidden-projections-worker19.json`. Its correctness
is not a hypothesis of the Lean argument.

## Kernel-checked semantics

The common module `BergeRUPN8ForbiddenBase.lean` proves the concrete
optional range check. For a finite list of pairs (r,c) consisting of
a forbidden rule and a clause, its Boolean row check is the conjunction
of the following requirements for every row:

1. The actual rule checker accepts the degree obstruction or six-star
   witness under subtree8Codes and degree cap 9.
2. The rule mask is contained in the fixed/optional union, checked
   by the exact bitwise containment test.
3. The clause equals the projection of that mask onto the optional
   positions, with false polarity and zero-based indices.

The generic semantic theorem `n8t0_forbidden_rows_sat` uses the
previously compiled `forbiddenProjectionCheck_sound`. If an actual
StarFreeModel F includes the fixed mask and assignment a agrees with
the canonical edge assignment below 35, then each checked row's
negative clause is true. Indeed, its falsity would mean all its
optional indices belong to F, while its fixed indices belong to F
by assumption; the whole checked forbidden mask would occur in the
model, contradicting rule_sound.

For each block Bxx, the new module `BergeRUPN8Forbiddenxx.lean`
contains a literal list of precisely the retained source-rule and
existing clause-constant pairs. Lean verifies the Boolean row check
by kernel reduction and separately verifies the exact list equality
between its clause projection and the original block's filtered
clauses. The theorem

    n8t0ForbiddenBxx_sat F hF hI a ha

then proves

    CNF.eval a ((n8t0Bxx.filter Prod.fst).map Prod.snd) = true

for the actual model and assignment hypotheses. The empty retained
block B08 is included. No new CNF is substituted for the imported
input, and no unretained clause is needed. All eighteen block
theorems are exported by `BergeRUPN8Forbidden.lean`.

This proves precisely the forbidden part of the root input. The
threshold clauses, retained LRAT derivation, and final root exclusion
are separate integration obligations. The graph-to-CNF step makes
no assumption about the solver or its proof, and no historical
certificate was regenerated or rebuilt.

## Verification record

All twenty new modules (the common base, the eighteen block modules,
and the aggregate import) compiled successfully with CPU affinity 1,
Lean `-j 1`, cached imports, and a 75-second timeout per module.
The base check completed in session 31092, B00 in session 84989,
and the remaining blocks and aggregate in session 57390. All exit
records are zero. The fifty-six axiom reports consist of two base
reports and three per block; only `propext`, `Classical.choice`,
and `Quot.sound` occur. In particular, the literal row and
projection checks use at most `propext`. The source scan found no
proof placeholders or added axioms.

Source rule JSON SHA-256:
`f91e092d34cad97f332e7fedb5be1a4c8c0953b2dec8292139f4ac47153340d3`.

Imported core input source SHA-256:
`76790c53ed5bf95db4ebc7b6916cdfbbdc46fe8c975ff2451bbe3f2a19e2acec`.

Projection manifest SHA-256:
`b7fcd4e76cf10b555fffc04181b37b7f312bd202aad521ab5dfc4304c5f2c32d`.

Aggregate source SHA-256:
`a3e81c3af03b10493d852f11d36d7c7d35502f968b35580af040938fb3cab79b`.

The complete verification inventory is
`formalizacion/verificacion/corte10/berge-rup-n8-forbidden-worker19.sha256`.
