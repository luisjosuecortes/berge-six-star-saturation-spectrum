# Exact degree and rank profile at edge deficit seven

Let $E$ be a finite simple Berge-six-star-saturated triple system on $6q$
vertices, with $|E|+7=20q$. Write $d(v)$ for ordinary degree, $N(v)$
for the literal shadow neighborhood, and call a vertex deficient if it has
no literal five-witness (five distinct incident edges matched to five
distinct noncentral vertices). Then:

* The degree-ten vertices are a union of isolated complete six-vertex
  triple systems. The remaining set $Z$ has twelve vertices and is isolated.
* $Z$ splits into two disjoint regular nine-blocks, each with four
  degree-nine core vertices and two ports of degree six or seven.
* There are exactly eight degree-nine vertices, three degree-seven
  vertices, and one degree-six vertex. Every other vertex has degree ten.
* The degree-six vertex is the unique deficient vertex. Precisely the
  three degree-seven vertices have at least six shadow neighbors.

## Proof

The degree-sum identity gives total degree defect
$\sum_v(10-d(v))=21$. Since this is at most 24, the certified degree-ten
isolation and counting lemmas show that the degree-ten vertices form
isolated complete six-blocks. The residual $Z$ has order divisible by six,
is isolated, has maximum degree nine, and carries all 21 defect units.
It is nonempty; order six is impossible because an isolated six-set must
be complete by saturation, forcing degree ten.

Let $W,L,Y$ be the vertices of $Z$ of degree at most eight, at most
seven, and exactly nine, respectively. The threshold budget gives
$$|Z|+|W|+|L|\le21.$$
We have $L\subseteq W$, $|Y|+|W|=|Z|$, and
$|Y|\le4|L|$ by the certified wide-neighbor and codegree bound.
The inequality $|Z|=|Y|+|W|\le4|L|+|W|$ together with
$|W|+|L|\le21-|Z|$ rules out $|Z|\ge18$:
in that case $|W|+|L|\le3$, so
$|Y|+|W|\le4|L|+|W|\le12$.
Thus $|Z|=12$.

There is a degree-nine vertex in $Z$, since otherwise all twelve
vertices would contribute at least two defect units. The certified
regular-block theorem applies with residual order twelve and defect
at most 24, giving a block $R=C\cup P$ of size six. Its four core vertices
have degree nine and its two ports have degree six or seven, at least
one of degree seven. In particular the defect of $R$ is at least ten.
The complement $Z\setminus R$ has six vertices. If none had degree nine, its
defect would be at least twelve, exceeding the total budget when added
to the defect of $R$. Hence a second regular block contains a degree-nine
vertex outside $R$. The regular-block intersection theorem makes the
blocks disjoint, because equality of the blocks would put that vertex in
$R$. Their union exhausts $Z$.

Let $X$ be the union of the two cores and $T$ the union of the two
port sets. Then $|X|=8$, every $x\in X$ has degree nine, and $|T|=4$.
If $a$ ports have degree six and $b$ degree seven, then
$$a+b=4,\qquad 8+4a+3b=21.$$
Thus $a=1,b=3$. For a degree-six regular port its link is complete on
four neighbors, so a five-witness is impossible by injectivity of the
leaves. Every other vertex has degree at least seven and therefore has
a five-witness by the deficient-degree theorem. A degree-seven regular
port has six shadow neighbors, whereas degree-six regular ports have
four and all degree-nine/ten vertices have five. This proves all the
claims.

## Formal verification and independent audit

New module: `formalizacion/CampaignII/BergeDeficitSevenProfile.lean`.
Certified statements:
`deficit_seven_residual_twelve`, `deficit_seven_two_regular_blocks`,
`fullRankAt_shadow_ge_five`, `regular_port_rank_and_width`,
`deficit_seven_exact_profile`, and `edge_deficit_seven_unique_deficient`.
The last is the additive edge-deficit corollary. The exact profile does
not assume a specific realization and does not rely on enumerating seeds.

Direct dependencies include `residual_isolated_24`,
`high_card_multiple_six_24`, `residual_degree_budget_five`,
`residual_nine_le_four_low`, `degree_nine_regular_block`,
`RegularNineBlock.disjoint_or_eq`, `RegularNineBlock.defect_bounds`,
`fullRankAt_of_degree_ge_seven`, and `high_degree_shadow_five`.
Lean 4.19.0, CPU 4, single thread, 60 s timeout, cached imports, exit 0:
all six new statements report exactly `propext`, `Classical.choice`,
`Quot.sound`. Two unused-Fintype linter warnings are harmless.
No sorry/admit, root edits or historical rebuild.

The earlier `BergeDeficitSevenDeficiency.lean` argument was read
independently: its threshold budget with at least three deficient
vertices forces residual order twelve, exactly three degree-six
deficient vertices and nine degree-nine vertices, contradicting the
wide-neighbor lemma. Its degree and shadow bounds use the literal
five-witness semantics. No missing inference was found. The new proof
above strengthens it by invoking regular-block structure rather than
assuming three deficient vertices.

The original 33-edge seed in `BergeDeficit7.lean` was not altered.
An independent Python exhaustive incidence-matching calculation on
its literal triples produced degree vector
`[9,9,9,9,7,6,9,9,9,9,7,7]`, shadow sizes
`[5,5,5,5,6,4,5,5,5,5,6,6]`, and matching ranks
`[5,5,5,5,5,4,5,5,5,5,5,5]`. All 187 missing triples passed the insertion
test; the original system is six-star-free. This is a separate
computational check (exit 0), not a replacement for the Lean certificate.
Seed file SHA-256:
`23f43dae59d49ff7d4cbd35b0bde5b847e3763ce29694e45695d6d5eb0f81f5b`.
