# Exact projection of forbidden local hypergraph masks to CNF

This note records the generic bridge proved in `formalizacion/CampaignII/BergeForbiddenCNF.lean`. It uses the already certified forbidden-mask theorem `LocalObstruction.rule_sound` and the actual `Std.Sat.CNF.Clause.eval` semantics used by the RUP checker.

## Encoding and hypotheses

Let the finite edge-index universe be Fin N and let codes decode injectively to actual hyperedges. Let F be an actual `StarFreeModel codes cap m F`: it has m selected indices, its decoded graph is Berge-six-star-free, and every ordinary vertex degree is at most cap.

The fixed included indices are the bits of mask I. The optional indices are the bits of mask A. Assume that every fixed index belongs to F. A checked forbidden rule r has the property that the entire set of indices in its mask cannot belong to F. In particular, for a rule with mask contained in I union A, at least one of its optional indices is absent from F.

The consecutive optional range has zero-based edge positions offset through offset+count-1. Lean variables use zero-based indices v, and DIMACS variables have labels v+1. Thus edge position i maps to Lean variable i-offset. The function `optionalAssignment offset count F v` returns the Boolean membership of edge offset+v in F when v<count and offset+v<N, and false otherwise. Counter variables outside the optional range may be assigned differently by the threshold encoding.

## Verified projection and clause soundness

The function `forbiddenClause N A offset r` filters the ascending list of optional indices by membership in the rule mask and maps each surviving index i to the negative literal (i-offset,false). Its proved membership characterization is exact:

    l belongs to forbiddenClause N A offset r
    iff there exists i in Fin N with i in A, i in r.mask,
        and l=(i-offset,false).

Suppose r.check codes cap=true and the rule mask is contained in I union A. Suppose also that assignment a agrees with the edge-membership assignment on every optional index. If the projected clause were false, each of its negative literals would be false. For each optional rule index i, this forces a(i-offset)=true and therefore i belongs to F. Each remaining rule index belongs to I and hence belongs to F by the fixed-inclusion assumption. Thus the whole forbidden rule mask is contained in F. The previously checked theorem `rule_sound` gives a contradiction. This proves `forbidden_clause_sound`. The argument also covers an empty projected clause: a checked rule wholly contained in I makes such a model impossible.

The Boolean function `ruleClauseProjectionCheck` verifies exact mask containment by a natural bitwise test and checks equality of the supplied clause with the literal projection. Equality checks every variable index, polarity, and list position. The theorem `checked_forbidden_clause_sound` combines the check with a separately certified rule. The function `forbiddenProjectionCheck` additionally checks the rule itself. Its soundness theorem accepts any assignment agreeing with `optionalAssignment` below count, with the optional range validated by `optionalRangeCheck`. In particular, it does not prescribe the assignment on auxiliary threshold variables.

The external generator's deduplication and subsumption are not trusted transformations here. Each retained input clause can be justified directly by a checked source rule and the exact projection check. No solver result or RUP derivation is assumed by the bridge.

## Exact optional count

Assume now that offset+count<=N and that the optional mask is exactly the consecutive range, as expressed by

    i in maskSet N A iff offset <= i.val < offset+count

for every i in Fin N. The map v -> offset+v is a bijection between the true optional variables below count and the selected optional edge indices F intersect maskSet N A. Injectivity follows by cancellation of the offset; surjectivity follows from the inverse i -> i.val-offset and the exact range hypothesis. This is proved by an explicit finite-set cardinality bijection in `optionalAssignment_card_eq_inter`.

If I and A are disjoint, I is contained in F, and F is contained in I union A, then F is the disjoint union of I and F intersect A. Taking cardinalities and using the proved equality between maskCount and maskSet.card gives

    |{v<count : optionalAssignment offset count F v=true}|
      = |F|-maskCount N I
      = m-maskCount N I.

The first equality is the conclusion of `optionalAssignment_prefix_count`; the second uses the model's exact size. This is the graph-side premise needed by the independently formalized prefix-count threshold encoding.

## Formal correspondence and validation

The new module imports only the previously compiled `BergeRUPChecker`. Nine public theorem axiom reports are present in the successful verification log. All use only propext, Classical.choice, and Quot.sound, with `optionalAssignment_eq` using only propext and Quot.sound. The first and only new compile exited 0, session 44048, with CPU affinity 1, Lean -j1, and timeout 75 seconds. No old certificate, proof, or historical module was rebuilt.

Source SHA-256: `9ef90d86ee3c05465e0b82104ba7adc86344847a4e0db13b4bebf91eac5f46b7`.

Compiled artifact SHA-256: `a9a336151d29070b1439eeaf389765b761f94ccd98081f926b51c8179675d94f`.

Successful log SHA-256: `aa4de7cff2c08f0bb60ee618f3728b8559de2d6a8da14a843488fde51ffe61c8`.

Logs and exit record: `formalizacion/verificacion/corte10/berge-forbidden-cnf-01.log` and `.exit`. No root imports were edited. This result certifies the generic graph-to-clause bridge and optional count, not the concrete root data, threshold clause family, or entire LRAT refutation by itself.
