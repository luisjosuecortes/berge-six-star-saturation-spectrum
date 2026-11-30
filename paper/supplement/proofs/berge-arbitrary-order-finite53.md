# Certified arbitrary-order bulk coverage and finite reduction to order 53

**Status.** Individually kernel-certified in `BergeResidueMinimalPads.lean`
and `BergeArbitraryOrderBulk.lean` (Corte 10). The new result replaces the
previous sufficient reduction cutoff 905 by 53. It relies on the existing
exact six-divisible spectrum and the coordinator's stronger residual
theorem `BergeResidualSharpBound.lean`. It does not assert that the
remaining finite realization questions have all been decided.

## 1. Five minimum-size full-rank residue pads

Write `ArbitraryRealized(n,m)` for existence of a literal saturated
simple three-uniform Berge-K_{1,6} system on Fin n with m edges. A full-rank
system has a five-witness at every vertex. Every full-rank system has
degree at least five at each vertex and therefore at least ceil(5n/3)
edges by the incidence identity. The following five full-rank saturated
systems attain this bound:

| Residue r | Pad order 6+r | Pad size p_r | Total degree defect d_r=10(6+r)-3p_r |
|---|---:|---:|---:|
| 1 | 7 | 12 | 34 |
| 2 | 8 | 14 | 38 |
| 3 | 9 | 15 | 45 |
| 4 | 10 | 17 | 49 |
| 5 | 11 | 19 | 53 |

Their actual finite triple sets are given in the new Lean definitions
`residueMinPad7` through `residueMinPad11`. Each comes with an explicit
incidence cover at every center and lists of literal five-witnesses,
including a witness at every vertex. The five existing Boolean checker
conditions (uniformity, incidence cover, witness validity, safe pairs,
and blocked triples) are checked by kernel reduction (`rfl`). The
existing soundness theorem proves saturation; `fullRank_of_nonempty`
gives full rank from the nonempty checked witness lists. Finally the
actual edge cardinality is checked, using the existing sorted-code
cardinality theorem and `decide`. The five resulting declarations are
`residueMinPad7_full`, `residueMinPad8_full`, `residueMinPad9_full`,
`residueMinPad10_full`, `residueMinPad11_full`.

For provenance, the bounded deterministic search is in
`experimentos/corte10/berge-residue-minimal-pads-worker27.cpp` and
its retained output is
`formalizacion/verificacion/corte10/berge-residue-minimal-pads-worker27-search.log`.
It uses the previous fast link-rank heuristic only to generate positive
candidate graphs. Each reported candidate is independently checked by
exact augmenting-path incidence matching at all centers, and by checking
every missing triple insertion. The emitter
`experimentos/corte10/berge-residue-minimal-pads-worker27-emit.py`
then constructs the explicit matching/cover certificates, and only the
five selected orders 7--11 are used. The search, generator, and external
checks are not trusted premises of the Lean proofs. No negative
conclusion is drawn from failure of the bounded search at any other
order. No previous certificate was regenerated.

## 2. Transport of the exact six-divisible spectrum

Let n=6q+r with q>=3 and 1<=r<=5. Put p=p_r=ceil(5(6+r)/3),
d_r=10(6+r)-3p, and D=10n-3m. Remove the intended full-rank pad:
the base order and size are 6(q-1) and m-p. The base defect is

    D_base = D-d_r = 20*3(q-1)-3(m-p).

The existing exact spectrum for q-1>=2 says that the base is realized
precisely at every size between 10(q-1)-4 and 20(q-1)-9, inclusive,
and at the exceptional upper sizes 20(q-1)-7 and 20(q-1).
Equivalently its allowed high-end defect conditions are D_base>=27
within the bulk lower bound, or D_base=21, or D_base=0.

The necessary lower bound at arbitrary order is

    5n <= 3m+12.

Since 5(6+r)<=3p<=5(6+r)+2, this is equivalent, for integer m,
to m>=p+10(q-1)-4. In particular m>=p, so there is no hidden
truncation in the natural subtraction m-p. Thus the base lies in the
known exact spectrum whenever

    D>=d_r+27, or D=d_r+21, or D=d_r,

under the stated lower-bound premise. Add the pad, using the certified
saturation-preserving full-rank disjoint-union theorem. Relabel the
literal union by the finite-sum equivalence to Fin n. The total edge
count is (m-p)+p=m, exactly. This proves the new theorem
`arbitrary_residue_bulk`. In particular the lower endpoint is attained
at every n>=18+r in that residue, without the analytic switching
construction or any large-order approximation.

The remaining high-end defect question for each nonzero residue is
bounded by D<=d_r+24, because D-d_r is divisible by three. The five
cutoffs are 58,62,69,73,77. In residue zero the existing exact theorem
already settles all orders. For n>=23 and D>77, every possible residue
is consequently covered as soon as 5n<=3m+12 and D+3m=10n.
This is kernel-certified in `arbitrary_bulk_above77`, with the
congruence accounted for by exact natural arithmetic. The theorem
does not assert existence for a target violating the degree-ten
upper bound (D is natural), or the necessary lower bound.

## 3. Combining with the stronger residual bound

The coordinator's independent module `BergeResidualSharpBound.lean`
certifies the structural estimate

    7 |Z| + 43 |H_cross| <= 5D,

where Z is obtained by removing the isolated complete six-vertex
blocks and H_cross denotes the remaining degree-ten vertices. It
also certifies the exact reduction `arbitrary_defect_reduction_sharp`:

    ArbitraryRealized(n,m) iff there exist n0,m0,c in N with
      ArbitraryRealized(n0,m0),
      7 n0 <= 5D, n=n0+6c, m=m0+20c, D+3m0=10n0,

whenever D+3m=10n. That theorem, not a duplicate or a conjectural
degree estimate, is imported in the present module. In particular
it preserves saturation on the actual residual vertex type. If D<=77,
then 7n0<=385, so n0<=55. The last two integer orders are impossible:

* If n0=54, then D>=76 by 7n0<=5D, but the identity
  D+3m0=540 forces D divisible by three. Neither 76 nor 77 is possible.
* If n0=55, then D>=77, hence D=77; the identity
  D+3m0=550 forces D=1 modulo three, contradicting D=77.

Therefore n0<=53. Conversely any literal saturated seed with the
specified parameters pads to the desired realization. This proves
`arbitrary_order_finite_53` for every D<=77. The proof explicitly
splits the only two excluded natural orders; no implicit numerical
approximation or rational floor is involved.

## 4. The global equivalence

For arbitrary natural n,m,D with D+3m=10n, the following exact
statement is now kernel-certified as `arbitrary_order_global_reduction53`:

    ArbitraryRealized(n,m)
    iff
      (23<=n and 5n<=3m+12 and 77<D)
      or
      (there exist n0,m0,c in N with
        ArbitraryRealized(n0,m0), n0<=53,
        n=n0+6c, m=m0+20c, D+3m0=10n0).

Indeed a realization with D<=77 gives the reduced seed by Section 3.
If D>77 and n>=23, the actual degree-counting lower bound gives the
first alternative. If D>77 and n<23, simply use the original graph
as its own seed with c=0 and n0=n<=22. Conversely the first
alternative is realized by Section 2, and the second by the certified
complete-six padding theorem. Thus this is an equivalence, not just
a sufficient construction for large n. It includes the tiny orders,
the empty graph, and the edge-count restrictions in their exact
natural arithmetic form. Sizes above the degree-ten upper bound
are excluded independently by the existing incidence identity.

The complete arbitrary-order spectrum is consequently determined by
the finite realization questions on orders 0 through 53, together
with the explicit unconditional bulk. For n>53, any still open
high-end candidate has D<=77 and must have a seed of the same
residue modulo six and same degree defect on order at most 53.
This result is substantially stronger than the earlier sufficient
cutoff 905; the finite range is not asserted to be computationally
cheap, nor is complete classification or literature priority claimed.

## 5. Validation and file correspondence

New source modules only:

* `formalizacion/CampaignII/BergeResidueMinimalPads.lean` (five checked
  pad existence declarations with explicit literal data).
* `formalizacion/CampaignII/BergeArbitraryOrderBulk.lean` (six reported
  theorems: residue pad existence and defect identity, residue bulk,
  global bulk above 77, finite reduction to 53, global equivalence).

Both were individually compiled with pinned Lean 4.19.0, CPU4 affinity,
one Lean thread and timeout 75s. The pad file compiled on its first
attempt. The initial bulk compile checked the coverage statements but
needed a more explicit two-case congruence proof for 54 and 55; the
second compile checked the full file and global equivalence. Both
final logs exit 0, without warnings; all eleven printed axiom reports
are subsets of `[propext, Classical.choice, Quot.sound]`.
There are no proof holes or unchecked native computations. The final
bulk log prints the exact three principal signatures. See the numbered
logs, exit files and SHA-256 manifest in `formalizacion/verificacion/corte10/`.
No previous module, root imports or Mathlib cache was modified/rebuilt.
Independent review and integrated validation remain separate checks.
