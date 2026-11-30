# Literal edge rigidity at deficit seven

Let $E$ be a finite simple three-uniform Berge-six-star-saturated
hypergraph on $6q$ vertices with $|E|+7=20q$. Define $Z$ to be the set
of vertices of degree less than ten. For disjoint vertex sets $C,P$ put

$$B(C,P)=\binom C3\;\cup\;\{\{a\}\cup r:a\in P,\ r\in\binom C2\}.$$

**Theorem.** There are disjoint six-vertex blocks $C\cup P$ and
$D\cup Q$ partitioning $Z$, with $|C|=|D|=4$, $|P|=|Q|=2$, and
all core vertices of degree nine. If $W$ is the set of degree-seven
vertices, then $W\subseteq P\cup Q$, $|W|=3$, and the literal induced
hypergraph is

$$E[Z]=B(C,P)\ \dot\cup\ B(D,Q)\ \dot\cup\ \{W\}.$$

In particular, each of the first two terms has exactly sixteen edges;
the residual has exactly thirty-three edges and is unique up to
isomorphism. In the whole hypergraph the remaining components are
isolated complete six-vertex triple systems.

## Proof

By the degree-sum identity the total defect is 21. Apply the exact
degree-profile and regular-block theorems at defect 21. The isolated
residual $Z$ is the disjoint union of two regular nine-blocks as above,
the eight core vertices have degree nine, exactly one port has degree
six, and the other three ports have degree seven. The definition of a
regular block forces every triple on its four-vertex core. The link of
each port contains every pair of its own core, so $B(C,P)$ and
$B(D,Q)$ are subhypergraphs of $E[Z]$.

Conversely, suppose an edge $e$ contains a core vertex $v\in C$. The
closed shadow neighborhood of $v$ equals $C\cup P$, so $e\subseteq
C\cup P$. If $e\subseteq C$, then $e\in\binom C3$. Otherwise choose
$a\in e\cap P$. The link of $a$ is either exactly $\binom C2$, or
$\binom C2$ with one additional pair disjoint from $C$. Since the
pair $e\setminus\{a\}$ contains $v\in C$, it must be a core pair.
Thus $e\in B(C,P)$. The argument for $D$ is identical. Every edge
meeting either core has thereby been classified.

An edge $e$ in $E[Z]$ meeting neither core contains only ports. For each
$a\in e$, its link cannot be the degree-six regular link, because that
link consists solely of pairs inside its own core. Thus every vertex of
$e$ has degree seven, and $e\subseteq W$. Both sets have size three,
so $e=W$.

It remains to show that the candidate $W$ actually is an edge. At least
one port $a$ of the first block has degree seven. Its regular link has
an additional pair $p$, disjoint from $C$, and $e=\{a\}\cup p\in E$.
Isolation places $e$ in $E[Z]$. For each $x\in p$, the regular-port
exterior codegree lemma gives codegree$(a,x)=1$. In a star-free triple
system a codegree-one shadow neighbor has degree at most seven, by the
already proved high-degree codegree bound. Consequently all vertices
of $e$ have degree at most seven, so $e$ meets neither core. The previous
classification yields $e=W$, as required.

For counting, the core contributes $\binom43=4$ edges; each of the two
ports contributes $\binom42=6$ distinct edges. These three classes are
disjoint, since each port is outside the core and appears in its own
class only. The two block families have disjoint vertex supports, so
they have no common (nonempty) triple. The triple $W$ has no core
vertex and therefore lies in neither family. This gives $16+16+1=33$
edges. The unique degree-six port lies in one block, and the only
choices in the description amount to relabeling vertices and swapping
the blocks. This proves isomorphism uniqueness of the residual. The
previous degree-ten isolation theorem supplies the complete six-blocks
on the remaining vertices. In particular, the classification uses the
literal hyperedge set and does not assume a particular enumerated seed.

## Formal correspondence

New module: `formalizacion/CampaignII/BergeDeficitSevenEdges.lean`.
`regularBlockEdges` is the literal finite-set construction $B(C,P)$.
`regularBlockEdges_subset`, `edge_touching_regular_core`, and
`port_exterior_edge_degree_seven` express the incidence classification.
`regularBlockEdges_card` counts the block edges.
`deficit_seven_exact_residual_edges` is the exact residual finite-set
equality at total defect 21, and `edge_deficit_seven_exact_residual_edges`
has the original edge-deficit hypothesis $|E|+7=20q$.
`deficit_seven_residual_edge_count` proves the disjointness necessary for
the literal residual edge count of 33. The statements on isomorphism uniqueness
and the full decomposition into complete degree-ten blocks follow in
ordinary mathematics from this equality and the prior isolation theorem;
no explicit isomorphism is asserted by this module.

## Verification

Lean 4.19.0 (commit `6caaee842e94`), cached dependencies only,
`timeout 75s taskset -c 3 lean -j1 -o .lake/build/lib/lean/CampaignII/BergeDeficitSevenEdges.olean CampaignII/BergeDeficitSevenEdges.lean`.
Both attempts exited 0. The second is the final version, without linter
warnings, and includes nine theorem axiom reports and two printed
signatures. All nine depend only on `propext`, `Classical.choice`, and
`Quot.sound`. No proof placeholders, new axioms, historical module edits,
root imports or Mathlib builds were used. The module has an individual
certificate; integrated build and author-distinct review are not asserted.

Logs: `formalizacion/verificacion/corte08/berge-deficit-seven-edges-01.log`
and `berge-deficit-seven-edges-02.log`, with corresponding `.exit` files.
Final source SHA-256:
`8e13325be3f19b3f1fbce0bb41fc26176b4f61a6e1818e21c73d177238cea0de`.
