# Exact minima at orders seven through eleven

**Status:** kernel-verified negative results and exact minima. The
new modules are `CampaignII/BergeSmallLowerObstructions.lean` and
`CampaignII/BergeSmallMinimum.lean`. The positive witnesses are reused
from worker-18 and the coordinator's checked composition modules.
No new search, regeneration of witnesses, or historical rebuild is used.

Let E be a finite simple three-uniform Berge-K_{1,6}-saturated
hypergraph, of order n and size m. Define L to be the vertices of
ordinary degree at most four, and A to be their complement. Put
a=|L| and b=|A|. The exact minima are

| Order | Minimum size |
| ---: | ---: |
| 7 | 10 |
| 8 | 11 |
| 9 | 12 |
| 10 | 13 |
| 11 | 15 |

## 1. Literal mixed-incidence budgets

The existing lower-bound lemmas give a≤4, and every triple of L is
present: inserting a missing triple there would not give any of its
three possible centers six incident edges. Every vertex of A has
degree at least five. Define t(e)=|e∩A| for each actual edge e,
let M be the actual edges with 1≤t(e)≤2, and K the edges with t(e)=1.
There are exactly choose(a,3) edges with t(e)=0 and at most
choose(b,3) with t(e)=3.

Double-counting the incidences of edges with A gives

    5b ≤ sum_{e in E} t(e).

For each triple, t(e)+3[t(e)=0]+[1≤t(e)≤2]≤3. Likewise
t(e)+2[t(e)=0]+[t(e)=1]≤2+[t(e)=3]. Summing the two pointwise
inequalities yields

    5b+3 choose(a,3)+|M| ≤ 3m,             (1)
    5b+2 choose(a,3)+|K| ≤ 2m+choose(b,3). (2)

The Lean theorem `small_mixed_edge_budgets` proves both inequalities
on literal filtered edge sets. In particular the second tracks
the one-active-edge slack, not just a coarse total degree bound.

## 2. Shadow and isolation obstructions

If a≥2 and b≤5, every vertex v of A has a shadow neighbor in L.
Otherwise it has at most b−1≤4 shadow neighbors and cannot have
a five-witness. Choose distinct x,y in L. The triple {v,x,y}
is missing, since v has no low neighbor. Any six-witness after
insertion must use this new edge, so its center belongs to the
triple. Neither x nor y has degree six after insertion. The
center must be v, and deleting its new representative edge and
leaf gives a five-witness at v, a contradiction. Consequently
the active vertices are covered by the active portions of the
mixed edges. Each mixed edge contains at most two active vertices,
which proves b≤2|M|. The declarations are `active_has_low_shadow`
and `active_card_le_two_mixed`.

If M is empty, every edge meeting A lies entirely in A, so A is
isolated. If b=6, saturation forces every triple on A to occur:
a missing one could not create a six-star centered inside an
isolated six-set. Hence m≥20. These are
`no_mixed_active_isolated` and `no_mixed_six_active_twenty`.

For the equality case below, a stronger lemma applies when a≥2,
b≤4 and K is empty. For each active vertex v choose two distinct
low vertices x,y. The triple {v,x,y} is missing because K is empty.
Insertion requires a five-witness at some vertex of the triple;
the degree-at-most-four vertices cannot have such a witness, so
v has one and has at least five distinct shadow neighbors. At most
three of these are active. Thus v has at least two distinct low
shadow neighbors x',y'. The triple {v,x',y'} is also missing.
Its insertion cannot use x' or y' as a center, and adds no new
shadow neighbor at v. Therefore its successful insertion implies
that v already has at least six shadow neighbors. At least three
of these are low.

Every edge incident to an active vertex v and a low shadow neighbor
belongs to M. When K is empty, each member of M has precisely two
active vertices and one low vertex. Thus the number of distinct
low shadow neighbors at v is at most its degree in M. We have shown
that every active vertex has degree at least three in M. This is
the literal theorem `four_active_mixed_degree_ge_three`. Summing
over A yields 3b≤2|M|. This argument needs neither an exhaustive
case search nor the equality of the individual active degrees.

## 3. Four negative cases

The existing bound 5b+3 choose(a,3)≤3m and a≤4 restrict the possible
values of a. All following calculations are exact natural-number
inequalities in Lean.

* n=7,m=8: only a=3,b=4 remains. Inequality (2) gives
  20+2+|K|≤16+4, impossible.
* n=7,m=9: a=2,3,4 remain. For a=2,b=5, (1) gives |M|≤2,
  contrary to b≤2|M|. For a=4,b=3, (2) gives
  15+8+|K|≤18+1, impossible. For a=3,b=4, (1) gives |M|≤4
  and (2) forces |K|=0. The stronger shadow argument yields
  12=3b≤2|M|≤8, contradiction.
* n=8,m=10: a=2 or 3. For a=2,b=6, (1) forces M empty,
  and the isolated six-set forces m≥20. For a=3,b=5, (1)
  gives |M|≤2, contrary to b≤2|M|.
* n=9,m=11: only a=3,b=6 remains. Inequality (1) forces
  M empty, hence m≥20.

The corresponding new declarations are
`small_exclude_seven_eight`, `small_exclude_seven_nine`,
`small_exclude_eight_ten`, and `small_exclude_nine_eleven`.
They are valid for any finite vertex type of the specified order.

## 4. Attained exact minima

The established arbitrary-order lower theorem
`arbitrary_order_lower` gives m≥floor((5(n−3)+2)/3)+1 for n≥3.
At orders seven through eleven this is 8,10,11,13,15.
The four exclusions improve the first three to 10,11,12. The
theorem `small_lower_seven_to_nine` states these improved bounds.
All five endpoints are attained, using the already compiled
declarations

| Pair | Existing positive theorem |
| --- | --- |
| (7,10) | small_missing_seed_7_10.realized |
| (8,11) | small_missing_seed_8_11.realized |
| (9,12) | residue3_defect54_seed |
| (10,13) | residue4_defect61_seed |
| (11,15) | residue5_defect65_seed |

The new `BergeSmallMinimum.lean` defines
`IsArbitraryMinimum n m := ArbitraryRealized n m ∧ ∀ k,
ArbitraryRealized n k → m ≤ k` and proves the five named
theorems `minimum_seven`, `minimum_eight`, `minimum_nine`,
`minimum_ten`, `minimum_eleven`. These statements certify both
existence and minimality, not a lower bound alone. They do not
classify intermediate or upper sizes. In particular the separate
new positive witnesses at (7,11) and (8,11) are not exclusions.

## 5. Validation and prior structural task

Both new modules were checked with Lean 4.19.0, CPU3 affinity,
`lean -j 1` and timeout75 using existing cached dependencies.
Final checks exited zero, with no warnings. All eleven public
axiom reports in BergeSmallLowerObstructions and all five in
BergeSmallMinimum list exactly propext, Classical.choice, Quot.sound.
The initial elaboration failures were repaired (parenthesization
of the sum, explicit filter membership, and a substitution of
the low vertex name). No proof holes or nonstandard axioms
occur in the final source. Logs and exact exit codes:

* `formalizacion/verificacion/corte10/berge-small-lower-obstructions-worker20-final.{log,exit}`
* `formalizacion/verificacion/corte10/berge-small-minimum-worker20-01.{log,exit}`

Final source SHA-256:

    BergeSmallLowerObstructions.lean
    ae36b7547009b16cfb02667e3fc70f79934c97221ee31a5124a7e021cb2fcfda
    BergeSmallMinimum.lean
    800b54ae187b7ff8e184006c0d4acf27e215de957455a99ba8e15bfe03bc8f5d

The earlier assigned deficit-seven forced residual edge-set and
ambient classification tasks are already preserved in the compiled
BergeDeficitSevenEdges, BergeDeficitSevenIso and BergeDeficitSevenAmbient
modules, with their English proofs and logs from cortes 08–09.
The canonical ambient map is an actual vertex equivalence and maps
the complete edge family of the fixed twelve-vertex model together
with q−2 isolated complete six-blocks onto E. Those successful
checks were not replayed. The earlier author-distinct audit of
worker-21's profile is retained at
`revision/worker20-berge-deficit-seven-profile-audit.md`.

The present negative proofs were motivated by worker-18's
conventional low-end argument, but the equality-case proof uses
the stronger mixed-degree bound and avoids assuming individual
degree or edge-family equality. Independent review of these new
modules is separate from the successful kernel checks.
